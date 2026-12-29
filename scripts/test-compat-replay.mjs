// Recheck the legacy, checked, direct and hybrid receipt routes on the
// actually selected official compiler. This suite never changes historical
// wire bytes or claims runtime DAG validation is independent kernel replay.
import assert from 'node:assert/strict'
import {mkdtempSync,rmSync,readFileSync,writeFileSync} from 'node:fs'
import {join} from 'node:path'
import {spawnSync} from 'node:child_process'
import {root} from '../mcp/contract.mjs'
import {stockLeanVersion} from './toolchains.mjs'

const bin=join(root,'.lake','build','bin',process.platform==='win32'?'peanis.exe':'peanis')
const dir=mkdtempSync(join(root,'.lake','compatible-replay-'))
const opts={cwd:root,encoding:'utf8',windowsHide:true,timeout:300000,maxBuffer:128<<20}
function invoke(cmd,args,want=0,extra={}) {
  const p=spawnSync(cmd,args,{...opts,...extra})
  assert.equal(p.status,want,p.error?.message||p.stderr||p.stdout?.slice(0,1500))
  return p
}
const cli=(args,want=0,extra={})=>invoke(bin,args,want,extra)
const j=(args,want=0,extra={})=>JSON.parse(cli(args,want,extra).stdout)
const lines=names=>names.map(n=>"'Replay."+n+"' does not depend on any axioms")
const ordinary=lines(['exportedNegative','exported'])
const checked=lines(['verified','paProof','paSound','paConsistent','exportedNegative','exported'])
const direct=lines(['directProof','paProof','paSound','paConsistent','exportedNegative','exported'])
const lineArray=s=>s.replaceAll('\r\n','\n').trimEnd().split('\n')
const v=stockLeanVersion(invoke('lean',['--version']).stdout)
function standalone(src,names){
  const path=join(dir,'Replay.lean')
  writeFileSync(path,src)
  const p=invoke('lean',['-M','4096','-T','10000000',path],0,
    {cwd:dir,env:{...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''}})
  assert.equal(p.stderr,'')
  const seen=lineArray(p.stdout)
  if (names===checked || names===direct) assert.deepEqual(seen,names)
  else for(const line of names) assert.ok(seen.includes(line))
}
try {
  const proof=join(root,'Examples','induction.json')
  const request=JSON.parse(readFileSync(proof,'utf8'))
  const task=join(dir,'task.json')
  writeFileSync(task,JSON.stringify([request[0],request[1],'?']))
  const wrong=join(dir,'wrong.json')
  writeFileSync(wrong,JSON.stringify(['pa',['=',0,0],'?']))
  assert.equal(j(['version']).lean,v)
  const old=cli(['emit',proof,task]).stdout
  const forcedSource=cli(['emit-checked',proof,task]).stdout
  const directSource=cli(['emit-direct',proof,task]).stdout
  standalone(old,ordinary)
  standalone(forcedSource,checked)
  standalone(directSource,direct)
  const legacy=j(['verify',proof,task])
  assert.equal(legacy.ok,true);assert.equal(legacy.kernel,true)
  assert.deepEqual(lineArray(legacy.stdout),ordinary)
  const exact=j(['verify-emit-checked',proof,task])
  assert.equal(exact.ok,true);assert.equal(exact.kernel,true)
  assert.equal(exact.engine,'certificate-stock');assert.equal(exact.receiptSchema,'peanis/checked-pa/v1')
  assert.equal(exact.emitCommand,'emit-checked');assert.equal(exact.verificationSource,'linked-stock-v1')
  assert.equal(exact.verifiedBool,true);assert.equal(exact.taskPinned,true)
  assert.deepEqual(lineArray(exact.stdout),checked);assert.equal(exact.stderr,'')
  assert.equal(exact.emittedSource,forcedSource)
  const d=j(['verify-direct',proof,task])
  assert.equal(d.ok,true);assert.equal(d.kernel,true)
  assert.equal(d.engine,'direct-stock');assert.equal(d.receiptSchema,'peanis/direct-pa/v1')
  assert.equal(d.verifiedBool,false);assert.equal(d.taskPinned,true)
  assert.deepEqual(lineArray(d.stdout),direct)
  const hybrid=j(['verify-fast',proof,task])
  assert.equal(hybrid.ok,true);assert.equal(hybrid.kernel,true)
  assert.equal(hybrid.engine,'legacy-stock-small');assert.equal(hybrid.receiptSchema,'peanis/legacy/v0')
  assert.equal(hybrid.emitCommand,'emit');assert.equal(hybrid.verifiedBool,true)
  assert.equal(cli(['emit-fast',proof,task]).stdout,old)
  assert.equal(j(['verify-checked',proof,wrong],1).ok,false)
  assert.equal(j(['verify-checked',task,task],1).ok,false)
  // A linked checked replay must succeed with the compiler matching the
  // executable's .olean files even if the ambient Elan pin is the other
  // supported release. The matching compiler is selected by Main.lean.
  const other=v==='4.33.1'?'4.37.1':'4.33.1'
  if(process.env.PEANIS_TEST_OTHER_TOOLCHAIN==='1'){
    const crossed=j(['verify-checked',proof,task],0,
      {env:{...process.env,ELAN_TOOLCHAIN:'leanprover/lean4:v'+other}})
    assert.equal(crossed.engine,'certificate-stock')
    assert.deepEqual(lineArray(crossed.stdout),checked)
  }
  console.log('Official Lean '+v+': legacy/checked/direct/hybrid receipt schemas, exact independent standalone audits, pin rejection and matching stock replay PASS')
} finally { rmSync(dir,{recursive:true,force:true}) }
