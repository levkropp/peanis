// Exercise the checked-in machine contract and the static site without a web server.
import assert from 'node:assert/strict'
import {spawnSync} from 'node:child_process'
import {readFileSync,readdirSync,existsSync} from 'node:fs'
import {join} from 'node:path'
import {createHash} from 'node:crypto'
import {runInNewContext} from 'node:vm'
import {root,reference,tools,resources,prompts} from '../mcp/contract.mjs'
import {stockLeanVersion} from './toolchains.mjs'

const read = file => readFileSync(join(root,file),'utf8').replaceAll('\r\n','\n')
const example = name => JSON.parse(read('Examples/'+name+'.json'))
const executable = join(root,'.lake','build','bin',process.platform==='win32'?'peanis.exe':'peanis')
function run(args,status=0,input) {
  const p = spawnSync(executable,args,{input,cwd:root,encoding:'utf8',timeout:240000,maxBuffer:128<<20})
  assert.equal(p.status,status,p.error?.message || p.stderr || (p.stdout??'').slice(0,400))
  return p.stdout
}
const cmd = (args,status=0) => JSON.parse(run(args,status))
function batch(requests) {
  const lines = requests.map(x=>JSON.stringify(x))
  const responses = run(['serve'],0,lines.join('\n')+'\n').trim().split('\n')
  assert.equal(responses.length,lines.length)
  return responses.map(x=>JSON.parse(x))
}
const {name,version,lean} = reference
const schema = JSON.parse(read('docs/request.schema.json'))
const compiler = spawnSync('lean',['--version'],{cwd:root,encoding:'utf8',windowsHide:true})
assert.equal(compiler.status,0,compiler.stderr)
const actualLean = stockLeanVersion(compiler.stdout)
assert.deepEqual(cmd(['--version']),{name,version,lean:actualLean,ok:true})
assert.deepEqual(cmd(['version']),cmd(['--version']))
assert.deepEqual(cmd(['reference']),reference)
assert.deepEqual(cmd(['schema']),schema)
assert.equal(lean,read('lean-toolchain').trim().split(':v')[1])
assert.ok(read('lakefile.toml').includes('version = "'+version+'"'))
const help = run(['help'])
for (const [syntax,description] of reference.commands) {
  assert.ok(help.includes(syntax) && help.includes(description),syntax)
}
for (const arg of ['-h','--help']) assert.equal(run([arg]),help)
run(['no-such-command'],2)
run(['verify'],2)
assert.equal(cmd(['check','Examples/absent.json'],2).ok,false)
const small = example('reflexivity')
assert.deepEqual(JSON.parse(run([],0,JSON.stringify(small)+'\n')),batch([small])[0])

// Evaluate the subset of JSON Schema used in request.schema.json. Do not
// infer proof acceptance from this syntactic test.
function matches(v,s=schema) {
  if (s.$ref) return matches(v,schema.$defs[s.$ref.split('/').at(-1)])
  if (s.anyOf) return s.anyOf.some(b=>matches(v,b))
  if (s.enum) return s.enum.includes(v)
  if ('const' in s) return s.const===v
  if (s.type==='array') {
    if (!Array.isArray(v) || v.length<(s.minItems??0) || v.length>(s.maxItems??Infinity)) return false
    return v.every((x,i)=>matches(x,s.prefixItems?.[i]??s.items))
  }
  if (s.type==='integer') return Number.isInteger(v) && v>=(s.minimum??0) && v<=(s.maximum??Infinity)
  if (s.type==='string') return typeof v==='string' && v.length>=(s.minLength??0)
  throw new Error('Unknown schema branch '+JSON.stringify(s))
}
const examples = reference.examples.map(({name})=>example(name))
for (const [i,result] of batch(examples).entries()) {
  const {name,theory,status} = reference.examples[i]
  assert.ok(matches(examples[i]),name)
  assert.equal(result.theory,theory,name)
  assert.equal(result.ok,status==='accepted',name)
  if(status==='open') assert.ok(result.issues.every(x=>x.reason==='hole') && result.issues.length>0,name)
  if(status==='rejected') assert.equal(result.issues[0].reason,'set_quantifier_in_comprehension')
}
const invalid = [
  [],['pa'],['pa','bot','hyp',true],['PA','bot','?'],['pa',['=',0,0],null],
  ['pa',['=',0,0],['rfl']],['aca0','bot',['receipt',[['bad',[],[-1]]]]],
  ['pa',['=',0,0],['use','add_comm',[]]],['pa',['=',0,0],['use','']],
  ['pa',['=',0,0],['library',[],['library',[],'rfl']]],
  ...[false,null,256,-1,0.5,'0',[],['v',1.2],['s',0,1],['*',0],['pair',0,-1]].map(t=>['pa',['=',t,t],'rfl'])
]
for(const [i,result] of batch(invalid).entries()) {
  assert.equal(matches(invalid[i]),false,JSON.stringify(invalid[i]))
  assert.equal(result.ok,false,JSON.stringify(invalid[i]))
}
const broken = ['','[','{}','not JSON',JSON.stringify(small)+'[]','["pa",["=",0.1,0],"rfl"]']
const recovery = run(['serve'],0,[...broken,JSON.stringify(small),''].join('\n')).trim().split('\n').map(v=>JSON.parse(v))
assert.deepEqual(recovery.map(o=>o.ok),[...broken.map(()=>false),true])

const library = cmd(['library'])
assert.equal(library.theory,'pa')
assert.equal(library.lemmas.length,112)
assert.deepEqual(cmd(['library-index']).lemmas,library.lemmas.map(({name,arity})=>({name,arity})))
const seen = new Set()
for(const {name,uses,notation} of library.lemmas) {
  assert.ok(!seen.has(name) && uses.every(n=>seen.has(n)),name)
  assert.ok(matches(['pa',notation,['use',name]]),name)
  seen.add(name)
}
assert.equal(cmd(['library','ADD_COMM']).lemmas.length,0)
const spec = (terms,code=0) => cmd(['specialize','add_comm',JSON.stringify(terms)],code)
const partial = spec([1]), whole = spec([2,3]), open = spec([['v',0]])
assert.equal(partial.remaining,1)
assert.equal(whole.remaining,0)
assert.equal(whole.closed,true)
assert.equal(open.closed,false)
assert.deepEqual(whole.imports,['zero_add','succ_add','add_comm'])
assert.deepEqual(batch([partial,whole,open].map(o=>['pa',o.goal,o.proof])).map(x=>x.ok),[true,true,false])
assert.equal(spec([1,2,3],1).error,'too_many_arguments')
assert.equal(spec([-1],1).ok,false)
assert.equal(cmd(['specialize','missing','[]'],1).error,'unknown_lemma')
assert.equal(cmd(['specialize','add_comm','{}'],1).ok,false)

// No missing anchors and no accidental dependence on Pages' URL rewriting.
const docs = readdirSync(join(root,'docs')).filter(path=>path.endsWith('.html'))
const content = Object.fromEntries(docs.map(n=>[n,read('docs/'+n)]))
assert.equal(docs.length,6)
for (const [file,html] of Object.entries(content)) {
  const ids = [...html.matchAll(/ id="([^"]+)"/g)].map(m=>m[1])
  assert.equal(new Set(ids).size,ids.length,'duplicate anchor in '+file)
  assert.ok(html.includes('Peanis v'+version) && html.includes('Lean '+lean),file)
  assert.ok(!html.includes('undefined') && !html.includes('NaN'),file)
  assert.equal((html.match(/aria-current="page"/g)??[]).length,1)
  for (const [,url] of html.matchAll(/ (?:src|href)="([^"]+)"/g)) {
    if(url.startsWith('https://')) {
      if(url.startsWith('https://github.com/levkropp/peanis/blob/main/'))
        assert.ok(existsSync(join(root,url.split('/blob/main/')[1].split('#')[0])),url)
      continue
    }
    const [rawPath,id] = url.split('#')
    const [path,query] = rawPath.split('?')
    assert.ok(existsSync(join(root,'docs',path||file)),url)
    if(query){const v=new URLSearchParams(query).get('v');assert.equal(v,createHash('sha256').update(read('docs/'+path)).digest('hex').slice(0,12),url)}
    if (id) assert.ok(content[path||file].includes('id="'+id+'"'),url)
  }
}
const decode = s=>s.replace(/<[^>]*>/g,'').replaceAll('&quot;','"').replaceAll('&lt;','<').replaceAll('&gt;','>').replaceAll('&amp;','&')
const panels = file=>[...content[file].matchAll(/<pre[^>]*>([\s\S]*?)<\/pre>/g)].map(m=>decode(m[1]))
const requests = file=>panels(file).flatMap(s=>{
  try {const v=JSON.parse(s);return Array.isArray(v)&&['pa','aca0'].includes(v[0])?[v]:[]}catch{return []}
})
assert.deepEqual(requests('library.html').slice(1),library.lemmas.map(l=>['pa',l.notation,['use',l.name]]))
assert.deepEqual(requests('language.html').slice(-examples.length),examples)
for(const {name} of [...tools,...prompts]) assert.ok(content['mcp.html'].includes(name),name)
for(const {uri} of resources) if(!uri.includes('/examples/')) assert.ok(content['mcp.html'].includes(uri),uri)
const wire = panels('mcp.html').filter(s=>s.startsWith('{"jsonrpc"')).flatMap(s=>s.split('\n').map(t=>JSON.parse(t)))
assert.equal(wire.length,7)
assert.deepEqual(wire[2].params.arguments.submission,example('induction'))
assert.deepEqual(wire[2].params.arguments.task,example('holes'))
assert.equal(wire[0].method,'server/discover')
const quick = [...requests('index.html'),...requests('language.html').slice(0,-examples.length),...requests('analysis.html'),requests('library.html')[0]]
for(const [i,res] of batch(quick).entries()) {
  assert.ok(matches(quick[i]))
  assert.equal(res.ok,!JSON.stringify(quick[i]).includes('"?"'),JSON.stringify(quick[i]))
}

const cutoff = runInNewContext(read('docs/cutoff.js')+'\ncutoffRequest')
const build = (k,n)=>JSON.parse(JSON.stringify(cutoff(k,n)))
assert.deepEqual(build(1,14),example('complex_cutoff'))
assert.throws(()=>build(-1,0),/Outside/)
assert.throws(()=>build(24,175),/Outside/)
assert.throws(()=>build(0,176),/Outside/)
let generated = 0
const actual = []
for(let k=0;k<=23;k++) for(let n=0;n<=175;n++){
  const r=build(k,n), cut=7*(k+1)
  assert.equal(!!r,n>=cut)
  if (!r) continue
  generated++
  assert.ok(matches(r))
  assert.equal(r[0],'pa')
  assert.equal(r[1][4],k)
  if(process.argv.includes('--all-cutoffs')||n===cut||n===cut+1||n===175) actual.push(r)
}
for(let i=0;i<actual.length;i+=64)
  for(const result of batch(actual.slice(i,i+64))) assert.ok(result.ok && result.theory==='pa')
console.log('Checked '+examples.length+' example outcomes, '+docs.length+' linked pages and '+generated+' cutoff requests. Peanis accepted all '+actual.length+' selected cutoffs.')
