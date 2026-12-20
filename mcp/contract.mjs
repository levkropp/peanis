// Shared by the stdio adapter, resource index and generated documentation.
import {readFileSync} from 'node:fs'
import {fileURLToPath} from 'node:url'
import {join} from 'node:path'

export const root = fileURLToPath(new URL('../', import.meta.url))
export const reference = JSON.parse(readFileSync(join(root,'docs','interface.json'),'utf8'))
export const names = reference.examples.map(x=>x.name)
export const serverInfo = {name:reference.name,version:reference.version}
export const capabilities = {tools:{}, resources:{}, prompts:{}}
export const modern = '2026-07-28'
export const legacy = ['2025-11-25','2025-06-18','2025-03-26']
export const instructions = 'Keep the original task intact. Use peanis_reference and peanis_index to discover syntax and lemmas. Check candidates before pinned verification. Only report kernel verification on ok and kernel.'
export const resources = [
  {uri:'peanis://guide',name:'Agent guide',mimeType:'text/markdown'},
  {uri:'peanis://reference',name:'Grammar and CLI contract',mimeType:'application/json'},
  {uri:'peanis://schema',name:'Request JSON Schema',mimeType:'application/schema+json'},
  {uri:'peanis://library',name:'Checked lemma index',mimeType:'application/json'},
  {uri:'peanis://checker',name:'PeanisPeanis program',mimeType:'application/json'},
  {uri:'peanis://checker/form',name:'Open ACA₀ checker formula',mimeType:'application/json'},
  ...reference.examples.map(({name,description})=>({uri:'peanis://examples/'+name,name,description,mimeType:'application/json'}))
]
export const prompts = [
  {name:'repair_proof',description:'Repair a proof with a fixed goal and theory.',
    arguments:[{name:'task',description:'Immutable Peanis task as JSON text',required:true}]},
  {name:'conserve_proof',description:'Convert an ACA₀ certificate to PA and verify the pinned output.',
    arguments:[{name:'submission',description:'ACA₀ submission as JSON text',required:true}]},
  {name:'audit_proof',description:'Verify both the ordinary proof and its PeanisPeanis execution against the task.',
    arguments:[{name:'task',description:'Immutable task as JSON text',required:true},
      {name:'submission',description:'Proposed submission as JSON text',required:true}]}
]

const request = {type:'array',minItems:3,maxItems:3,
  description:'Peanis [theory,goal,proof]. Use pa or aca0 with "?" for an open proof.'}
const task = {...request,description:'Immutable original [theory,goal,proof]. Only theory and expanded goal are compared.'}
const pinned = {task,submission:request}
function tool(name,description,properties,optional=[]) {
  return {name:'peanis_'+name,description,
    inputSchema:{type:'object',properties,required:Object.keys(properties).filter(k=>!optional.includes(k)),additionalProperties:false},
    annotations:{readOnlyHint:true,destructiveHint:false,idempotentHint:true,openWorldHint:false}}
}
export const tools = [
  tool('reference','Read the proof grammar, repair workflow and verification boundaries.',{}),
  tool('example','Read a bundled request. holes and mertens are open. forbidden is an intentional rejection.',
    {name:{type:'string',enum:names}}),
  tool('index','List verified PA lemma names with the number of leading number binders.',{}),
  tool('library','Discover checked PA lemmas with their formulas, notation and dependencies. Filter by a substring or pass the empty string.',
    {query:{type:'string',maxLength:128}}),
  tool('specialize','Instantiate leading number binders of a PA lemma. Returns the expanded goal, proof, imports and closed flag.',
    {name:{type:'string',minLength:1,maxLength:128},terms:{type:'array',description:'Peanis terms, outermost first.'}}),
  tool('check','Check a proof or return holes, local goals and hypotheses. An optional task pins the goal.',
    {request,task},['task']),
  tool('trials','Try multiple proof trees against one immutable task. Each result has its own ok and issues.',
    {task,proofs:{type:'array',minItems:1,maxItems:64,description:'Candidate proof fields only.'}}),
  tool('expand','Expand all named dependencies and tactics into checked primitive JSON.',
    {request,task},['task']),
  tool('conserve','Eliminate set reasoning from an accepted ACA₀ proof. Returns the PA certificate for the same formula.',
    {task:{...task,description:'Expected PA output task ["pa",goal,"?"].'},submission:request}),
  tool('verify','Check a pinned submission and replay its independent export in Lean. Require ok and kernel.',pinned),
  tool('emit','Emit standalone Lean source for a checked submission. Supply task to pin it.',
    {request,task},['task']),
  tool('checker','Read the PeanisPeanis rules and input slot order. For the raw predicate read peanis://checker/form.',{}),
  tool('self','Execute the PeanisPeanis rules, check the pin and compare with the reference checker.',pinned),
  tool('self_verify','Replay the certificate and a PeanisPeanis computation in Lean against the task. Require ok and kernel.',pinned),
  tool('self_emit','Emit standalone Lean source including the checker program, agreement theorems and a computation receipt.',pinned),
  tool('reflect','Make a separate ACA₀ submission proving a small pinned input passes the checker. For larger inputs use peanis_self_verify.',pinned)
]
