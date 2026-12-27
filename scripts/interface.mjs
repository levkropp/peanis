// Machine-readable contract shared by the CLI, MCP adapter and static site.
// The actual parser and the checker remain authoritative.
import { readFileSync, writeFileSync } from 'node:fs'
import { readdirSync } from 'node:fs'
import assert from 'node:assert/strict'
const root = new URL('../',import.meta.url)
const read = path => readFileSync(new URL(path,root),'utf8').replaceAll('\r\n','\n')
const version = read('lakefile.toml').match(/^version = "(.+)"$/m)[1]
const lean = read('lean-toolchain').trim().split(':v')[1]
const commands = [
  ['serve','Read one JSON request per line and return one report per line.'],
  ['check FILE [TASK]','Check the submission and report every reachable diagnostic.'],
  ['verify FILE [TASK]','Check and replay the ordinary Lean export. Require both ok and kernel.'],
  ['emit FILE [TASK]','Write a self-contained Lean file to stdout.'],
  ["verify-direct FILE TASK","UNRELEASED option: official-stock direct PA derivation, task pin required. New receipt schema; unsupported or failed direct replay uses labelled legacy stock fallback."],
  ["emit-direct FILE TASK","UNRELEASED option: standalone direct stock PA source with explicit direct receipt schema, or labelled legacy source for unsupported modes."],
  ['expand FILE [TASK]','Return the checked primitive JSON proof with every dependency included.'],
  ['library [QUERY]','Verify the library and list lemmas matching a case-sensitive substring.'],
  ['library-index','Verify the library and return names and arities.'],
  ['specialize NAME TERMS','Instantiate leading number quantifiers using a JSON array of terms.'],
  ['conserve FILE [PA_TASK]','Convert an accepted ACA₀ proof with a first-order conclusion into an explicit PA proof.'],
  ['self FILE [TASK]','Run PeanisPeanis and compare with the reference checker.'],
  ['self-verify FILE [TASK]','Replay the input, checker program, agreement proof and execution receipt in Lean.'],
  ['self-emit FILE [TASK]','Print the standalone Lean self-verification file.'],
  ['reflect FILE [TASK]','Materialize an ordinary ACA₀ proof for a small successful checker computation.'],
  ['checker [form]','Return the checker program metadata, or the raw formula with three number slots.'],
  ['reference','Print the machine-readable language and CLI reference.'],
  ['schema','Print JSON Schema for requests, including incomplete proofs.'],
  ['version','Print release and Lean versions as JSON.'],
  ["verify-fast FILE TASK","Experimental hybrid stock-only proof receipt, exact certificate checked for large PA proofs; small or unsupported proofs use labelled legacy stock. Retain the actual emitCommand named in the result."],
  ["emit-fast FILE TASK","Emit the deterministic hybrid route; if verify-fast falls back, use the response's emitCommand instead."],
  ["verify-checked FILE TASK","Force experimental exact certificate-specific stock receipt for supported PA proofs, with labelled legacy fallback."],
  ["emit-checked FILE TASK","Emit standalone certificate-specific exact proof when supported; otherwise unchanged legacy source."],
  ["verify-emit-checked FILE TASK","Verify the task-pinned exact checked proof and return its matching standalone source in emittedSource on success. Retain its actual schema/emitCommand and independently replay the source in stock Lean."],
  ["compressed-pack PROOF OUT [auto|raw|brotli]", "Candidate compressed proof byte transport; exclusive output; reports original and packed SHA-256 separately."],
  ["compressed-unpack PACK OUT PROOF_SHA256", "Reconstruct exact proof bytes only after external canonical SHA-256, bounds and integrity checks; exclusive output."],
  ["check-compressed PACK TASK PROOF_SHA256", "Decode and pin the original task, then use unchanged check; exact existing stdout and exit code."],
  ["verify-compressed PACK TASK PROOF_SHA256", "Decode and pin original task, then unchanged ordinary official stock replay. Retain original uncompressed proof SHA-256."],
  ["verify-emit-checked-compressed PACK TASK PROOF_SHA256", "Decode and pin original task, then unchanged checked emitter and official stock replay; existing actual receipt schema/emitCommand and stdout preserved."],
  ["encode-dag REPLAY OUT", "Untrusted deterministic encoding of existing PA primitive V3 sharing tables into a PC4 direct DAG packet; exclusive output and packet SHA-256."],
  ["check-dag PC4 TASK [LIMITS]", "Check direct primitive DAG rows under an independently normalized explicit closed PA task; runtime acceptance is not a standalone kernel replay receipt."],
  ["dag-compress PC4 OUT [auto|raw|brotli]", "Compress direct DAG bytes in the independent bounded PNC transport; exclusive output and external packet SHA-256."],
  ["check-dag-packed PACK TASK PC4_SHA256 [LIMITS]", "Decode bounded PNC bytes with externally pinned PC4 SHA-256, then call the same direct DAG checker; no legacy proof reconstruction."]
]
const examples = {
  holes:'Resolve two induction holes for zero plus n.',
  zero_add:'Prove the task in holes by manual induction.',
  reflexivity:'Check zero equals zero.',
  peanispeanis:'Prove in ACA₀ that PeanisPeanis accepts the PA reflexivity example.',
  library:'Combine a local lemma with named library results.',
  divides_self:'Reuse a subproof to exhibit a divisor.',
  multiples:'Form a set of multiples by arithmetic comprehension.',
  polynomial:'Prove a polynomial identity by normalization.',
  induction:'Generate the base case and induction step.',
  rewrite:'Use an equality in context.',
  conservation:'Prove the zero_add goal via set comprehension and membership induction.',
  rational_sum:'Add one half to negative one third.',
  rational_error:'Certify an absolute difference of at most one sixth between one half and one third.',
  complex_product:'Check the square of the imaginary unit.',
  rational_triangle:'Combine rational error bounds across different denominators.',
  complex_product_enclosure:'Bound a complex product at a requested precision.',
  complex_series_limit:'Bound the error for every partial sum after an explicit cutoff.',
  complex_series_is_cauchy:'Exhibit the cutoff for the Cauchy property at every precision.',
  complex_cutoff:'Specialize the complex limit bound at index fourteen.',
  complex_square_modulus:'Give a uniform modulus for the linear approximation to complex squaring.',
  series_existence:'Construct a partial-sum graph with arithmetic comprehension.',
  series_uniqueness:'Determine the values of any graph satisfying the recurrence.',
  forbidden:'Reject set quantification in a comprehension predicate.',
  mertens:'Open PA research task with a proposed integer Mertens bound.'
}
const files = readdirSync(new URL('Examples/',root)).filter(n=>n.endsWith('.json')).sort()
assert.deepEqual(files,Object.keys(examples).map(name=>name+'.json').sort())
const records = Object.entries(examples).map(([name,description])=>{
  const [theory] = JSON.parse(read('Examples/'+name+'.json'))
  const status = ['holes','mertens'].includes(name) ? 'open' : name==='forbidden' ? 'rejected' : 'accepted'
  return {name,theory,status,description}
})
// A bare token is a string. Brackets describe the literal array shape.
const term = [
  ['0..255','Unary natural literal.'],
  ['[v,i]','Number variable at de Bruijn index i.'],
  ['[s,a]','Successor.'],['[+,a,b]','Addition.'],['[*,a,b]','Multiplication.'],
  ['[pair,a,b]','(a+b)²+a, an injective code for pairs.']
]
const rational = [
  ['[a,b,d]','(a−b)/(d+1).'],['[qneg,U]','Negation.'],
  ['[q+,U,V]','Rational sum.'],['[q*,U,V]','Rational product.'],
  ['[qscale,U,n,d]','Multiply U by n/(d+1).']
]
const complex = [
  ['[a,b,c,e,d]','((a−b)+i(c−e))/(d+1).'],
  ['[c+,X,Y]','Complex sum.'],['[c*,X,Y]','Complex product.'],
  ['[cscale,X,n,d]','Multiply X by n/(d+1).']
]
const formula = [
  ['bot','Falsity.'],['[=,a,b]','Equality of number terms.'],
  ['[in,a,i]','Membership in set variable i.'],
  ['[imp,A,B]','Implication.'],['[all,A]','Universal number binder.'],
  ['[allS,A]','Universal set binder.'],['[not,A]','A → ⊥.'],
  ['[and,A,B]','¬(A → ¬B).'],['[iff,A,B]','Conjunction of the two implications.'],
  ['[ex,A]','Existential number binder, encoded by ¬∀¬.'],
  ['[exS,A]','Existential set binder, encoded by ¬∀¬.'],
  ['[ind,P]','Induction schema with number slot 0 for the motive.'],
  ['[comp,P]','Arithmetic comprehension schema with number slot 0 for the predicate.'],
  ['[le,a,b]','There exists a natural gap w with a+w=b.'],
  ['[lt,a,b]','S(a) ≤ b.'],['[within,a,b,r]','|a−b| ≤ r.'],
  ['[qeq,U,V]','Rational equality by cross multiplication.'],
  ['[qle,U,V]','Rational order by cross multiplication.'],
  ['[qnear,U,V,r,k]','Absolute error at most r/(k+1).'],
  ['[ceq,X,Y]','Equality of both complex coordinates.'],
  ['[cnear,X,Y,r,k]','Each coordinate has absolute error at most r/(k+1).'],
  ['[peanispeanis,a,b,c]','ACA₀ checker predicate on theory, formula and proof codes.'],
  ['mertens','Proposed closed PA research formula. Its proof is open.']
]
const proof = [
  ['?','Report the goal and context. Always rejected.'],
  ['hyp','Match an assumption by syntactic equality.'],
  ['rfl','Prove a=a.'],
  ['[intro,D]','For A → B, prove B with A added.'],
  ['[gen,D]','Introduce a fresh number. Shift number indices in the context.'],
  ['[genS,D]','Introduce a fresh set. Shift set indices in the context.'],
  ['[mp,A,D,E]','For B, prove A → B and A.'],
  ['[have,A,D,E]','Prove A once, then prove the goal with A added.'],
  ['[dne,D]','Prove the double negation of the goal.'],
  ['[absurd,D]','Prove falsity.'],
  ['[both,D,E]','Prove both sides of a conjunction.'],
  ['[left,B,D]','For A, prove A ∧ B.'],
  ['[right,A,D]','For B, prove A ∧ B.'],
  ['[spec,P,a,D]','For P[a], prove ∀n P.'],
  ['[specS,P,i,D]','For P at set index i, prove ∀X P.'],
  ['[witness,a,D]','For ∃n P, prove P[a] with ∀n ¬P added by the encoding.'],
  ['[witnessS,i,D]','Use set variable i as an existential witness.'],
  ['[obtain,P,D,E]','Prove ∃n P, then the shifted goal under a fresh n and P.'],
  ['[obtainS,P,D,E]','Prove ∃X P, then the shifted goal under a fresh X and P.'],
  ['[subst,P,a,b,D,E]','For P[b], prove a=b and P[a].'],
  ['[trans,a,D,E]','For b=c, prove b=a and a=c.'],
  ['[congrS,D]','For S(a)=S(b), prove a=b.'],
  ['[congr,t,a,b,D]','Prove t[a]=t[b] from a=b. The template t binds number slot 0.'],
  ['[symm,D]','Prove the reversed equality.'],
  ['[rw,a,b,D,E]','Prove a=b, then the goal after capture-avoiding replacement of every a by b.'],
  ['[induct,D,E]','Prove the base and the successor step under the induction hypothesis.'],
  ['[ind,P]','Exact induction axiom for arithmetical P.'],
  ['[comp,P]','Exact comprehension axiom for arithmetical P, in ACA₀.'],
  ['[inj,a,b]','S(a)=S(b) → a=b.'],['[nz,a]','S(a)≠0.'],
  ['[add0,a]','a+0=a.'],['[addS,a,b]','a+S(b)=S(a+b).'],
  ['[mul0,a]','a·0=0.'],['[mulS,a,b]','a·S(b)=a·b+a.'],
  ['[use,name,...terms]','Use a prior PA lemma. Instantiate any prefix of its outer number binders.'],
  ['[library,rows,D]','Outer proof only. Check all [name,formula,proof] rows in order, then prove the goal.'],
  ['simp','Use hypotheses, arithmetic reductions and local rewrites.'],
  ['ring','Prove equality by commutative semiring normalization.'],
  ['induction','Try one arithmetic induction with automatic base and step.'],
  ['auto','Try simplification, one induction and polynomial normalization in order.'],
  ['[receipt,trace]','Expand PeanisPeanis receipt rows from reflect into ordinary ACA₀ proof steps.']
]
const notation = {
  'i':'natural index', 'a,b,c,d,e,k,n,r,t':'number terms', 'A,B,P':'formulas',
  'U,V':'rational expressions', 'X,Y':'complex expressions', 'D,E':'proofs',
  'name':'nonempty lemma name',rows:'array of [name,formula,proof]',trace:'array of [rule name,term arguments,earlier row indices]'
}
const metadata = {
  name:'peanis',version,lean,request:['theory','formula','proof'],
  theories:{pa:'First-order Peano arithmetic.',aca0:'Two-sorted arithmetic with arithmetical induction and comprehension.'},
  pin:'Keep the task immutable. verify requires the same expanded formula and theory. conserve pins the PA output.',
  indices:'Independent number and set indices. Zero is the nearest binder of its sort.',
  exitCodes:{0:'success or clean serve EOF',1:'rejected request',2:'usage or I/O failure'},
  commands,notation,syntax:{term,rational,complex,formula,proof},examples:records
}
const ref = name => ({$ref:'#/$defs/'+name})
const array = item => ({type:'array',items:item})
const tuple = (...items) => ({type:'array',prefixItems:items,minItems:items.length,maxItems:items.length})
const name = {type:'string',minLength:1}
const param = id => {
  for(const [chars,kind] of [['i','index'],['abcdeknrt','term'],['ABP','formula'],['UV','rational'],['XY','complex'],['DE','proof']])
    if(id.length===1 && chars.includes(id)) return ref(kind)
  if(id==='name') return name
  if(id==='rows') return array(tuple(name,ref('formula'),ref('proof')))
  if(id==='trace') return array(tuple(name,array(ref('term')),array(ref('index'))))
  throw new Error('unknown slot '+id)
}
const shape = ([pattern,description]) => {
  if(pattern==='0..255') return {type:'integer',minimum:0,maximum:255,description}
  if(!pattern.startsWith('[')) return {const:pattern,description}
  const [head,...fields] = pattern.slice(1,-1).split(',')
  if(head==='a') return {...tuple(...[head,...fields].map(param)),description}
  if(head==='use') return {type:'array',prefixItems:[{const:head},name],minItems:2,items:ref('term'),description}
  return {...tuple({const:head},...fields.map(param)),description}
}
const defs = {index:{type:'integer',minimum:0}}
for(const [kind,grammar] of Object.entries(metadata.syntax))
  defs[kind]={anyOf:grammar.filter(([p])=>!p.startsWith('[library,')).map(shape)}
defs.submission = {anyOf:[ref('proof'),shape(proof.find(([p])=>p.startsWith('[library,')))]}
const schema = {
  $schema:'https://json-schema.org/draft/2020-12/schema',
  title:'Peanis '+version+' request',
  description:'Syntactic shapes only. Scope, theory, dependencies, task pinning and acceptance require Peanis.',
  ...tuple({enum:['pa','aca0']},ref('formula'),ref('submission')),$defs:defs
}
for(const [file,value] of [['interface.json',metadata],['request.schema.json',schema]]) {
  const path = 'docs/'+file
  const str = JSON.stringify(value,null,2)+'\n'
  if(process.argv.includes('--check')) assert.equal(read(path),str,'stale '+path)
  else writeFileSync(new URL(path,root),str)
}
console.log('Interface '+version+' with '+records.length+' examples and '+proof.length+' proof forms.')
