// Telescoping partial sums z*n/(n+1). Parameters may have either sign.
// Each proof uses the ordinary Peanis calculus after script expansion.
import { library, vars, add, mul, s, eq, le, pair, mem, imp, implies, and, ex, all,
  gen, intro, intros, induction, mp, ap, use, via, sym, rw, witness, both, left, right,
  split, spec, obtain, lower, neg, iff, have } from './pa.mjs'
import { W, leTrans, leEq, mulLe, same, mono, scale, rebase, absMul } from './estimates.mjs'

const { rows,lemma } = library()
export { rows as series }
const [a,p,m,i,j,d,k,n,l,r,z,t,y,h] = vars('a p m i j d k n l r z t y h')
const N = s(n), L = s(l), D = s(d), K = s(k)
const Q = (p,m,d) => [p,m,d]
const C = [p,m,i,j,d]
const qs = (x,n) => ['qscale',x,n,n], cs = (x,n) => ['cscale',x,n,n]
const near = (x,y,k) => ['qnear',x,y,1,k], cnear = (x,y,k) => ['cnear',x,y,1,k]
const mass = add(p,m), other = add(i,j), R = add(mass,other)
const condition = (r,k,n) => le(mul(r,s(k)),n)
const small = (r,k,d,n) => le(mul(r,k),mul(d,s(n)))
const bound = (p,m,r) => W(p,m,r)
const enough = (r,k,d,n) =>
  leTrans(mul(r,s(k)),n,mul(s(d),s(n)),'hyp',witness(s(mul(d,s(n)))))
const massBound = (p,m) => use('within_mass',p,m)
const real = mono(p,m,mass,R,massBound(p,m),use('le_add_right',mass,other))
const imag = mono(i,j,other,R,massBound(i,j),use('le_add_left',mass,other))

// The numerator at step n has been scaled by the common positive
// denominator (d+1)(n+1). The recurrence clears (n+1)(n+2).
const step = (a,n,t,y) => eq(mul(y,s(n)),add(mul(t,s(s(n))),a))
lemma('series_step',[a,n],step(a,n,mul(a,n),mul(a,N)),'ring')
lemma('series_step_unique',[a,n,t,y],
  implies(eq(t,mul(a,n)),step(a,n,t,y),eq(y,mul(a,N))),
  intros(2,mp(eq(mul(y,N),mul(mul(a,N),N)),use('mul_cancel_pos',y,mul(a,N),n),
    via(add(mul(t,s(N)),a),'hyp',rw(t,mul(a,n),'hyp',sym(use('series_step',a,n)))))))
lemma('series_remainder',[a,n],eq(add(mul(a,n),a),mul(a,N)),sym(['mulS',a,n]))

// Avoid expanding a positive denominator or precision into a successor
// in the algebraic identity. No cancellation at zero is used.
const tail = (p,m,d,k,n) => mul(add(mul(p,mul(d,s(n))),mul(mul(m,n),d)),k)
const tailRad = (d,n) => mul(mul(d,mul(d,s(n))),1)
lemma('series_error_scaled',[p,m,r,d,k,n],
  implies(bound(p,m,r),small(r,k,d,n),W(tail(p,m,d,k,n),tail(m,p,d,k,n),tailRad(d,n))),
  intros(2,rebase(mul(p,mul(d,k)),mul(m,mul(d,k)),tail(p,m,d,k,n),tail(m,p,d,k,n),
    tailRad(d,n),mono(mul(p,mul(d,k)),mul(m,mul(d,k)),mul(r,mul(d,k)),tailRad(d,n),
      scale(p,m,r,mul(d,k)),leTrans(mul(r,mul(d,k)),mul(d,mul(r,k)),tailRad(d,n),
        leEq(mul(r,mul(d,k)),mul(d,mul(r,k))),
        rw(tailRad(d,n),mul(d,mul(d,N)),use('mul_one',mul(d,mul(d,N))),
          mulLe(d,d,mul(r,k),mul(d,N),same(d))))))))
const error = (p,m,r,b) => ap(use('series_error_scaled',p,m,r,D,K,n),
  [W(p,m,r),b],[small(r,K,D,n),enough(r,k,d,n)])
lemma('rational_series_limit',[p,m,d,k,n],
  imp(condition(mass,k,n),near(Q(p,m,d),qs(Q(p,m,d),n),k)),
  intro(error(p,m,mass,massBound(p,m))))
lemma('complex_series_limit',[p,m,i,j,d,k,n],
  imp(condition(R,k,n),cnear(C,cs(C,n),k)),intro(both(error(p,m,R,real),error(i,j,R,imag))))

// A common upper bound for the two indices bounds their distance.
// Splitting on the order of indices gives a sharp one-unit Cauchy error.
lemma('within_max',[n,l,z],implies(le(n,z),le(l,z),W(n,l,z)),
  intros(2,both(leTrans(n,z,add(l,z),'hyp',use('le_add_left',l,z)),
    leTrans(l,z,add(n,z),'hyp',use('le_add_left',n,z)))))
const diff = (p,m,n,l) => add(mul(p,n),mul(m,l))
const P = diff(p,m,n,l), M = diff(m,p,n,l)
const spanRad = mul(mul(d,N),L)
lemma('series_span_bound',[p,m,r,d,k,n,l,z],
  implies(W(p,m,r),W(n,l,z),le(mul(mul(r,k),z),spanRad),
    W(mul(P,k),mul(M,k),spanRad)),
  intros(3,mono(mul(P,k),mul(M,k),mul(mul(r,z),k),spanRad,
    scale(P,M,mul(r,z),k,absMul(p,m,n,l,r,z)),
    rw(mul(mul(r,z),k),mul(mul(r,k),z),'ring','hyp'))))
const span = (z,lo,hi,h) => ap(use('series_span_bound',p,m,r,d,k,n,l,z),[W(p,m,r)],
  [W(n,l,z),ap(use('within_max',n,l,z),[le(n,z),lo],[le(l,z),hi])],
  [le(mul(mul(r,k),z),spanRad),h])
const rK = mul(r,k)
lemma('series_span',[p,m,r,d,k,n,l],
  implies(W(p,m,r),small(r,k,d,n),small(r,k,d,l),W(mul(P,k),mul(M,k),spanRad)),
  intros(3,split(W(mul(P,k),mul(M,k),spanRad),le(n,l),
    span(l,'hyp',same(l),mulLe(rK,mul(d,N),l,L,'hyp',use('le_succ',l))),
    span(n,same(n),mp(neg(le(n,l)),use('le_of_not_le',n,l)),
      leTrans(mul(rK,n),mul(mul(d,L),N),spanRad,
        mulLe(rK,mul(d,L),n,N,'hyp',use('le_succ',n)),leEq(mul(mul(d,L),N),spanRad))))))
const change = (p,m) => mul(add(mul(mul(p,n),mul(d,L)),mul(mul(m,l),mul(d,N))),k)
const cRad = mul(mul(mul(d,N),mul(d,L)),1)
lemma('series_cauchy_scaled',[p,m,r,d,k,n,l],
  implies(W(p,m,r),small(r,k,d,n),small(r,k,d,l),W(change(p,m),change(m,p),cRad)),
  intros(3,rebase(mul(mul(P,k),d),mul(mul(M,k),d),change(p,m),change(m,p),cRad,
    mono(mul(mul(P,k),d),mul(mul(M,k),d),mul(spanRad,d),cRad,
      scale(mul(P,k),mul(M,k),spanRad,d,ap(use('series_span',p,m,r,d,k,n,l),
        [W(p,m,r)],[small(r,k,d,n)],[small(r,k,d,l)])),
      leEq(mul(spanRad,d),cRad)))))
const cauchy = (p,m,r,b) => ap(use('series_cauchy_scaled',p,m,r,D,K,n,l),
  [W(p,m,r),b],[small(r,K,D,n),enough(r,k,d,n)],[small(r,K,D,l),enough(r,k,d,l)])
lemma('rational_series_cauchy',[p,m,d,k,n,l],
  implies(condition(mass,k,n),condition(mass,k,l),near(qs(Q(p,m,d),n),qs(Q(p,m,d),l),k)),
  intros(2,cauchy(p,m,mass,massBound(p,m))))
lemma('complex_series_cauchy',[p,m,i,j,d,k,n,l],
  implies(condition(R,k,n),condition(R,k,l),cnear(cs(C,n),cs(C,l),k)),
  intros(2,both(cauchy(p,m,R,real),cauchy(i,j,R,imag))))

// General sequence uniqueness. Graph may be partial and need not be given
// by a formula. Induction is arithmetical with a free set parameter.
const graph = (n,t) => mem(pair(n,t))
const wherePrev = (n,t,y) => and(graph(n,t),step(a,n,t,y))
const prev = (n,y) => imp(graph(s(n),y),ex(t,wherePrev(n,t,y)))
const init = all(y,imp(graph(0,y),eq(y,0)))
const recurrence = all(n,all(y,prev(n,y)))
const unique = (n,y) => imp(graph(n,y),eq(y,mul(a,n)))
const getPrev = mp(graph(N,y),spec(h,prev(n,h),y,spec(h,all(z,prev(h,z)),n)))
const getEq = mp(graph(n,t),spec(h,unique(n,h),t),left(step(a,n,t,y)))
const base = gen(y,intro(via(0,mp(graph(0,y),spec(h,imp(graph(0,h),eq(h,0)),y)),
  sym(['mul0',a]))))
const next = gen(y,intro(obtain(t,wherePrev(n,t,y),getPrev,
  ap(use('series_step_unique',a,n,t,y),[eq(t,mul(a,n)),getEq],
    [step(a,n,t,y),right(graph(n,t))]))))
export const uniqueness = lower(['aca0',
  all(a,['allS',implies(init,recurrence,all(n,all(y,unique(n,y))))]),
  gen(a,['genS',intros(2,induction(n,base,next))])])

// Existence is separate from uniqueness. Arithmetic comprehension creates the
// graph, and the PA pairing theorem rules out collisions at other arguments.
const belongs = (x,t) => eq(x,pair(t,mul(a,t)))
const defines = x => ex(t,belongs(x,t))
const clause = x => iff(mem(x),defines(x))
const useAt = x => spec(h,clause(h),x)
const atIndex = n => {
  const x = pair(n,mul(a,n))
  return mp(defines(x),right(imp(mem(x),defines(x)),useAt(x)),witness(n,'rfl'))
}
const fromGraph = (n,y) => {
  const x = pair(n,y)
  return obtain(t,belongs(x,t),
    mp(mem(x),left(imp(defines(x),mem(x)),useAt(x))),
    have(and(eq(n,t),eq(y,mul(a,t))),mp(belongs(x,t),use('pair_inj',n,y,t,mul(a,t))),
      via(mul(a,t),right(eq(n,t)),rw(t,n,sym(left(eq(y,mul(a,t)))),'rfl'))))
}
const starts = gen(y,intro(via(mul(a,0),fromGraph(0,y),['mul0',a])))
const steps = gen(n,gen(y,intro(witness(mul(a,n),
  both(atIndex(n),rw(y,mul(a,N),fromGraph(N,y),use('series_step',a,n)))))))
const existsGraph = and(init,and(recurrence,all(n,graph(n,mul(a,n)))))
export const existence = lower(['aca0',all(a,['exS',existsGraph]),
  gen(a,['obtainS',all(h,clause(h)),['@comp',h,defines(h)],
    ['witnessS',0,both(starts,both(steps,gen(n,atIndex(n))))]])])

// Quantified convergence and Cauchy conditions. These witnesses use no
// search, minimum principle or choice over a family of approximations.
const [cut] = vars('cut')
function convergence(name,args,r,x,scaled,near) {
  const cutoff = mul(r,K)
  const limit = imp(le(cut,n),near(x,scaled(x,n),k))
  const bothLarge = implies(le(cut,n),le(cut,l),near(scaled(x,n),scaled(x,l),k))
  lemma(name+'_series_converges',args,all(k,ex(cut,all(n,limit))),
    gen(k,witness(cutoff,gen(n,use(name+'_series_limit',...args,k,n)))))
  lemma(name+'_series_is_cauchy',args,all(k,ex(cut,all(n,all(l,bothLarge)))),
    gen(k,witness(cutoff,gen(n,gen(l,use(name+'_series_cauchy',...args,k,n,l))))))
}
convergence('rational',[p,m,d],mass,Q(p,m,d),qs,near)
convergence('complex',C,R,C,cs,cnear)
