// Uniform first-order approximation of z ↦ z² on the rational complex
// plane. The two denominators are independent. All bounds use the larger
// of the two absolute coordinate errors, as in the series development.
import {library,vars,s,mul,add,le,eq,imp,implies,close,ex,gens,intros,mp,ap,use,
  witness,both,left,right,and,rw} from './pa.mjs'
import {W,leEq,leTrans,mulLe,mono,rebase,scale,same} from './estimates.mjs'
const {rows,lemma}=library()
export {rows as differentiation}
const [a,b,c,f,p,m,i,j,d,e,k,r,t] = vars('a b c f p m i j d e k r t')
const z=[a,b,c,f], h=[p,m,i,j]
const box = (x,r)=>and(W(x[0],x[1],r),W(x[2],x[3],r))
const plus = (x,y)=>x.map((t,n)=>add(t,y[n]))
const times = (x,k)=>x.map(t=>mul(t,k))
const prod = (x,y)=>[add(mul(x[0],y[0]),mul(x[1],y[1])),add(mul(x[1],y[0]),mul(x[0],y[1]))]
const flip = x=>[x[1],x[0],x[3],x[2]]
const cmul = (x,y)=>[...plus(prod(x,y),prod(x.slice(2),y.slice(2)).reverse()),
  ...plus(prod(x,y.slice(2)),prod(x.slice(2),y))]

// Work with raw denominator terms e,d until the final specialization.
// L = (z+h)² with denominator F, B = z(z+2h) with denominator G.
// The signed numerator of L-B is precisely h² times e² G.
const zh=plus(times(z,d),times(h,e))
const A=cmul(zh,zh), B=cmul(z,plus(times(z,d),times(plus(h,h),e)))
const F=mul(mul(e,d),mul(e,d)), G=mul(e,mul(e,d)), M=mul(mul(e,e),G)
const raw=plus(times(A,G),times(flip(B),F)), H=cmul(h,h)
const radius=add(mul(r,r),mul(r,r)), error=mul(radius,M)
const coord=(x,i,r)=>W(x[i],x[i+1],r)
const project=(x,i,r,pr)=>(i===0?left:right)(coord(x,2-i,r),pr)
const square=ap(use('complex_mul_bound',...h,...h,r,r),[box(h,r)],[box(h,r)])
// Work a monomial at a time. A single ring normalization of the whole
// signed polynomial would repeat hundreds of distributivity steps.
const [x,y,u,v,w,g,o]=vars('x y u v w g o')
const EE=mul(e,e)
const expansion=(a,b,p,q)=>[
  mul(add(mul(a,d),mul(p,e)),add(mul(b,d),mul(q,e))),
  mul(a,add(mul(b,d),mul(add(q,q),e))),mul(p,q)]
const combine=(z,w)=>z.map((t,n)=>add(t,w[n]))
const exact=([x,u,p],k=EE)=>eq(x,add(mul(u,d),mul(p,k)))
const diagonal=(a,p)=>expansion(a,a,p,p)
const paired=(a,b,p,q)=>combine(expansion(a,b,p,q),expansion(b,a,q,p))
lemma('square_diagonal',[a,p,d,e],exact(diagonal(a,p)),'ring')
lemma('square_pair',[a,b,p,m,d,e],exact(paired(a,b,p,m)),'ring')
const s1=[x,u,p], s2=[y,v,m]
lemma('square_collect',[...s1,...s2,d,w],implies(exact(s1,w),exact(s2,w),exact(combine(s1,s2),w)),
  intros(2,rw(x,exact(s1,w)[2],'hyp',rw(y,exact(s2,w)[2],'hyp'))))
const shift=(x,y,u,v)=>add(add(x,y),add(u,v))
lemma('add_shuffle',[x,y,u,v],eq(shift(x,y,u,v),shift(x,u,y,v)),'ring')
lemma('add_shuffle_rev',[x,y,u,v],eq(shift(x,y,u,v),shift(x,v,y,u)),'ring')
const sameDen=eq(o,mul(d,g))
const recover=eq(add(mul(p,mul(w,g)),add(mul(y,g),mul(u,o))),
  add(mul(m,mul(w,g)),add(mul(x,g),mul(v,o))))
lemma('square_cross',[...s1,...s2,d,w,g,o],implies(exact(s1,w),exact(s2,w),sameDen,recover),
  intros(3,rw(x,exact(s1,w)[2],'hyp',rw(y,exact(s2,w)[2],'hyp',rw(o,mul(d,g),'hyp')))))
const diag=(a,p)=>[diagonal(a,p),use('square_diagonal',a,p,d,e)]
const mix=(a,b,p,q)=>[paired(a,b,p,q),use('square_pair',a,b,p,q,d,e)]
const collect=([x,hx],[y,hy])=>ap(use('square_collect',...x,...y,d,EE),[exact(x),hx],[exact(y),hy])
const triple=n=>[A[n],B[n],H[n]]
function shuffled(n,proof) {
  return triple(n).reduceRight((body,t)=>{
    const [l,r]=t.slice(1)
    const args=[l[1],l[2],r[1],r[2]]
    const out=n===2?shift(l[1],r[1],l[2],r[2]):shift(l[1],r[2],l[2],r[1])
    return rw(t,out,use(n===2?'add_shuffle':'add_shuffle_rev',...args),body)
  },proof)
}
const coordProof=[
  collect([combine(diagonal(a,p),diagonal(b,m)),collect(diag(a,p),diag(b,m))],mix(f,c,j,i)),
  collect(mix(b,a,m,p),[combine(diagonal(c,i),diagonal(f,j)),collect(diag(c,i),diag(f,j))]),
  shuffled(2,collect(mix(a,c,p,i),mix(b,f,m,j))),
  shuffled(3,collect(mix(b,c,m,i),mix(a,f,p,j)))]
const cross=n=>ap(use('square_cross',...triple(n),...triple(n+1),d,EE,G,F),
  [exact(triple(n)),coordProof[n]],[exact(triple(n+1)),coordProof[n+1]],
  [eq(F,mul(d,G)),'ring'])
const axis=n=>rebase(mul(H[n],M),mul(H[n+1],M),raw[n],raw[n+1],error,
  scale(H[n],H[n+1],radius,M,project(H,n,radius,square)),cross(n))
lemma('square_remainder_scaled',[...z,...h,d,e,r],imp(box(h,r),box(raw,error)),
  intros(1,both(axis(0),axis(2))))

// If 2rk ≤ d then 2r² e² G dk ≤ r F G. No division by r or h.
const cut = (r,k,d)=>le(mul(r,add(k,k)),d)
const precision=mul(d,k), target=mul(mul(F,G),r)
const twice=mul(r,add(k,k)), factor=mul(mul(r,M),d)
const estimate=leTrans(mul(error,precision),mul(twice,factor),target,
  leEq(mul(error,precision),mul(twice,factor)),
  leTrans(mul(twice,factor),mul(d,factor),target,
    mulLe(twice,d,factor,factor,'hyp',same(factor)),leEq(mul(d,factor),target)))
const rem=mp(box(h,r),use('square_remainder_scaled',...z,...h,d,e,r))
const finalAxis=n=>mono(mul(raw[n],precision),mul(raw[n+1],precision),
  mul(error,precision),target,scale(raw[n],raw[n+1],error,precision,
    project(raw,n,error,rem)),estimate)
lemma('square_precision_scaled',[...z,...h,d,e,r,k],
  implies(box(h,r),cut(r,k,d),box(times(raw,precision),target)),
  intros(2,both(finalAxis(0),finalAxis(2))))

// Restore positive denominators. Set ρ = r/(d+1), with |h|∞ ≤ ρ.
// For 2ρ(k+1) ≤ 1, the error is at most ρ/(k+1).
const D=s(d), E=s(e), K=s(k)
const Z=[...z,e], H0=[...h,d], H2=[...plus(h,h),d]
const sum=['c+',Z,H0]
const approx=['cnear',['c*',sum,sum],['c*',Z,['c+',Z,H2]],r,add(d,mul(D,k))]
lemma('complex_square_linearization',[...Z,...H0,r,k],implies(box(h,r),cut(r,K,D),approx),
  intros(2,rw(s(add(d,mul(D,k))),mul(D,K),'ring',
    ap(use('square_precision_scaled',...z,...h,D,E,r,K),[box(h,r)],[cut(r,K,D)]))))

// Quantify over every precision, base point, increment and radius.
// The choice of the modulus does not depend on the base point.
const cutoff=s(add(k,k))
lemma('complex_square_modulus',[k],ex(t,close([...Z,...H0,r],
  implies(box(h,r),le(mul(r,s(t)),D),approx))),
  witness(cutoff,gens([...Z,...H0,r],intros(2,
    ap(use('complex_square_linearization',...Z,...H0,r,k),
      [box(h,r)],[cut(r,K,D),rw(add(K,K),s(cutoff),'ring','hyp')])))))
