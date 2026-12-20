// Check every shipped example as a consumer with only stock Lean would.
// Decode the emitted constructor tables separately from the Lean elaborator
// and compare their complete syntax to the pinned primitive expansion.
import assert from 'node:assert/strict'
import {spawnSync} from 'node:child_process'
import {mkdtempSync,rmSync,readFileSync,writeFileSync} from 'node:fs'
import {join} from 'node:path'
import {root,reference} from '../mcp/contract.mjs'

const exe = join(root,'.lake','build','bin',process.platform==='win32'?'peanis.exe':'peanis')
const isolated = mkdtempSync(join(root,'.lake','stock-'))
const opts = {encoding:'utf8',timeout:300000,maxBuffer:128<<20,windowsHide:true}
function cli(args,status=0) {
  const p=spawnSync(exe,args,{...opts,cwd:root})
  assert.equal(p.status,status,p.error?.message || p.stderr || (p.stdout??'').slice(0,300))
  return p.stdout.replaceAll('\r\n','\n')
}
function decode(table) {
  const values = []
  for (const row of table.split('\n')) {
    const [op,...refs] = row.split(' ')
    const fields = refs.map(word=>{
      if(/^n\d+$/.test(word)) return Number(word.slice(1))
      assert.ok(/^\d+$/.test(word) && Number(word)<values.length,'invalid reference '+word)
      return values[Number(word)]
    })
    switch(op) {
      case 'z': values.push(0); break
      case 'hyp': case 'bot': values.push(op); break
      case 'refl': values.push('rfl'); break
      case 'law': values.push(fields[0]); break
      default: values.push([op,...fields])
    }
  }
  return values.at(-1)
}
function stock(input,ok) {
  writeFileSync(join(isolated,'Replay.lean'),input)
  const replay = spawnSync('lean',['Replay.lean'],{...opts,cwd:isolated,env:{...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''}})
  assert.equal(replay.status,ok?0:1,replay.error?.message || replay.stderr || replay.stdout.slice(0,600))
  if (ok) {
    const claims = ['exportedNegative','exported']
    if (input.includes('theorem errorBound :')) claims.push('errorBound')
    for(const name of claims)
      assert.ok(replay.stdout.includes("'Replay."+name+"' does not depend on any axioms"),replay.stdout)
  } else assert.match(replay.stdout,/error:/)
}
let accepted = 0, rejected = 0
try {
  for(const {name,theory,status} of reference.examples) {
    const file = join(root,'Examples',name+'.json')
    const request = JSON.parse(readFileSync(file,'utf8'))
    const task = join(isolated,'task.json')
    writeFileSync(task,JSON.stringify([theory,request[1],'?']))
    if(status!=='accepted') {
      assert.equal(JSON.parse(cli(['emit',file,task],1)).ok,false)
      rejected++
      continue
    }
    const src = cli(['emit',file,task])
    assert.doesNotMatch(src,/^import Peanis|native_decide|sorryAx|Classical\.choice|^\s*axiom\b|\b(?:admit|sorry)\b/m)
    assert.ok(src.includes('theorem verified : Peanis.accept Peanis.Theory.'+theory+' target certificate :='))
    assert.ok(src.includes('by decide +kernel'))
    if (name==='complex_square_modulus') assert.match(src,/open Peanis\.ReplayBlock/)
    const tables = [...src.matchAll(/^  peanis_table% "([^"]+)"/gm)]
    assert.equal(tables.length,2)
    const fromSource = [theory,...tables.map(m=>decode(m[1]))]
    const expanded = cli(['expand',file,task]).trim()
    assert.ok(JSON.stringify(fromSource)===expanded,'exported syntax mismatch for '+name)
    const estimate = ['qnear','cnear'].includes(request[1][0])
    assert.equal(src.includes('theorem errorBound :'),estimate)
    stock(src,true)
    accepted++
    if (name==='reflexivity') {
      const changed = src.replace(/theorem exported :\s+\(0 = 0\)/,'theorem exported : (0 = 1)')
      assert.notEqual(changed,src)
      stock(changed,false)
    }
    if (name==='rational_error') {
      const precision = src.replace('.natAbs * (5 + 1) ≤','.natAbs * (6 + 1) ≤')
      const numerator = src.replace('Int.subNatNat 1 0 * Int.ofNat 3','Int.subNatNat 2 0 * Int.ofNat 3')
      for(const changed of [precision,numerator]) {
        assert.notEqual(changed,src)
        stock(changed,false)
      }
    }
    if (name==='complex_square_modulus') {
      // Break an imported premise in a split replay while keeping both
      // the final goal and every emitted block boundary unchanged.
      const broken = src.replace('\nhyp\n','\n?\n')
      assert.notEqual(broken,src)
      stock(broken,false)
    }
  }
} finally { rmSync(isolated,{recursive:true,force:true}) }
console.log('Stock Lean replayed '+accepted+' pinned examples. Refused '+rejected+' open or invalid exports and changes to the theorem, precision and numerator.')
