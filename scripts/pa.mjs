// Script notation shared by the analysis developments. Capture is handled by
// resolving names to Peanis indices at the point where an expression is used.
// The output contains ordinary JSON. Nothing here can add a checker rule.
export const v = name => ({ variable: name })
export const vars = names => names.split(' ').map(v)
export const add = (a,b) => ['+',a,b], mul = (a,b) => ['*',a,b], s = a => ['s',a]
export const eq = (a,b) => ['=',a,b], le = (a,b) => ['le',a,b], lt = (a,b) => ['lt',a,b]
export const pair = (a,b) => ['pair',a,b], mem = (a,i=0) => ['in',a,i]
export const imp = (a,b) => ['imp',a,b], neg = a => ['not',a], and = (a,b) => ['and',a,b]
export const iff = (a,b) => ['iff',a,b]
export const all = (x,p) => ['@all',x,p], ex = (x,p) => ['@ex',x,p]
export const close = (xs,p) => xs.reduceRight((b,x) => all(x,b),p)
export const implies = (...xs) => xs.reduceRight((goal,a) => imp(a,goal))
export const intro = d => ['intro',d], gen = (x,d) => ['@gen',x,d]
export const intros = (n,d) => n ? intro(intros(n-1,d)) : d
export const gens = (xs,d) => xs.reduceRight((b,x) => gen(x,b),d)
export const induction = (x,base,step) => ['@induct',x,base,step]
export const obtain = (x,q,d,body) => ['@obtain',x,q,d,body]
export const gap = (x,a,b,body,d='hyp') => obtain(x,eq(add(a,x),b),d,body)
export const witness = (x,d='ring') => ['witness',x,d]
export const both = (l,r) => ['both',l,r], left = (b,d='hyp') => ['left',b,d], right = (a,d='hyp') => ['right',a,d]
export const use = (name,...args) => ['use',name,...args]
export const mp = (p,f,x='hyp') => ['mp',p,f,x]
export const ap = (f,...xs) => xs.reduce((d,[p,x]) => mp(p,d,x),f)
export const have = (p,d,body) => ['have',p,d,body]
export const sym = (d='hyp') => ['symm',d], absurd = d => ['absurd',d]
export const via = (t,d,...rest) => ['trans', t, d, rest.length === 1 ? rest[0] : via(...rest)]
export const rw = (a,b,d,body='ring') => ['rw',a,b,d,body]
export const spec = (x,p,t,d='hyp') => ['@spec',x,p,t,d]
export const subst = (x,p,a,b,d,body) => ['@subst',x,p,a,b,d,body]
export const congr = (x,t,a,b,d='hyp') => ['@congr',x,t,a,b,d]

// Given p → goal and ¬p → goal, use double negation of the goal.
export const split = (goal,p,yes,no) => ['dne',intro(
  mp(neg(p),intro(mp(goal,'hyp',no)),intro(mp(goal,'hyp',yes))))]

export function lower(ast, scope=[]) {
  if (typeof ast === 'object' && !Array.isArray(ast)) {
    const index = scope.indexOf(ast.variable)
    if (index === -1) throw new Error('unbound ' + ast.variable)
    return ['v',index]
  }
  if (!Array.isArray(ast)) return ast
  const [tag,x,...rest] = ast
  if (typeof tag !== 'string' || !tag.startsWith('@')) return ast.map(t => lower(t,scope))
  if (!x.variable || scope.includes(x.variable)) throw new Error('shadowed variable ' + x.variable)
  const nested = [x.variable,...scope]
  return [tag.slice(1), ...rest.map((t,i) => {
    const bind = tag === '@induct' ? i === 1 : tag === '@obtain' ? i !== 1 : i === 0
    return lower(t,bind ? nested : scope)
  })]
}

export function library() {
  const rows = []
  function lemma(name, xs, goal, proof) {
    if (rows.some(([n]) => n === name)) throw new Error('duplicate ' + name)
    rows.push([name,lower(close(xs,goal)),lower(gens(xs,proof))])
  }
  return { rows, lemma }
}
export const encode = rows => '[\n' + rows.map(r => '  ' + JSON.stringify(r)).join(',\n') + '\n]\n'
