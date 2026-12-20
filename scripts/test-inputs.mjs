// A changed include_str input must invalidate an incremental build even
// when its Lean source is identical. Exercise the actual Lake configuration
// in a small, disposable project, including the separate Tests library.
import {mkdtempSync,rmSync,readFileSync,writeFileSync,mkdirSync,copyFileSync} from 'node:fs'
import {join,dirname} from 'node:path'
import {spawnSync} from 'node:child_process'
import assert from 'node:assert/strict'
import {root} from '../mcp/contract.mjs'
const tmp = mkdtempSync(join(root,'.lake','inputs-'))
const files = ['Peanis/Arithmetic.json','Peanis/Analysis.json','Peanis/Self/Checker.json',
  'docs/interface.json','docs/request.schema.json','Examples/zero_add.json']
const copy = name=>{
  const path=join(tmp,name)
  mkdirSync(dirname(path),{recursive:true})
  copyFileSync(join(root,name),path)
}
function lake(...args) {
  const p=spawnSync('lake',args,{encoding:'utf8',cwd:tmp,timeout:60000,windowsHide:true})
  assert.equal(p.status,0,p.error?.message || p.stdout+p.stderr)
  return p.stdout
}
try {
  for (const name of ['lakefile.toml','lake-manifest.json','lean-toolchain',...files]) copy(name)
  const contents = (path,i)=>'def embedded'+i+' := include_str "'+path+'"\n'
  writeFileSync(join(tmp,'Peanis.lean'),files.slice(0,-1).map(contents).join(''))
  writeFileSync(join(tmp,'Tests.lean'),contents(files.at(-1),files.length-1))
  const test = (path,i,changed)=>{
    const lib = i===files.length-1?'Tests':'Peanis'
    lake('build',lib)
    const n = Array.from(readFileSync(join(tmp,path),'utf8').replaceAll('\r\n','\n')).length
    assert.ok(n>0)
    const src = 'import '+lib+'\n#eval embedded'+i+'.length\n'
    writeFileSync(join(tmp,'Length.lean'),src)
    const observed = lake('env','lean','Length.lean')
    assert.equal(Number(observed.trim()),n,path+(changed?' stale after JSON-only edit':' unexpected initial contents'))
  }
  for(const [i,path] of files.entries()) {
    // Normalize the temporary inputs so include_str sees identical LF bytes
    // on every platform, then change a JSON file without editing its module.
    const file=join(tmp,path)
    const base=readFileSync(file,'utf8').replaceAll('\r\n','\n')
    writeFileSync(file,base)
    test(path,i,false)
    writeFileSync(file,base+'   \n')
    test(path,i,true)
  }
  console.log('Six JSON-only edits recompiled their embedded data in a disposable checkout.')
} finally {
  rmSync(tmp,{recursive:true,force:true})
}
