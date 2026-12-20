// General order, interval arithmetic and complex error propagation, in PA.
// All signs are represented by differences. Denominators use successor offsets.
import { library, vars, add, mul, s, eq, le, imp, implies, and, intro, intros, mp,
  ap, use, via, sym, rw, witness, gap, both, left, right, split } from './pa.mjs'

const { rows,lemma } = library()
export { rows as estimates }
const [a,b,c,d,e,f,p,n,q,m,r,t,u,k,x,y,i,j] =
  vars('a b c d e f p n q m r t u k x y i j')
export const W = (p,n,r) => ['within',p,n,r]
export const up = (p,n,r,pr) => left(le(n,add(p,r)),pr)
export const down = (p,n,r,pr) => right(le(p,add(n,r)),pr)
export const leTrans = (a,b,c,ab,bc) => ap(use('le_trans',a,b,c),[le(a,b),ab],[le(b,c),bc])
export const leEq = (a,b,d='ring') => mp(eq(a,b),use('le_of_eq',a,b),d)
export const addLe = (a,b,c,d,p,q) => ap(use('add_le_add',a,b,c,d),[le(a,b),p],[le(c,d),q])
export const mulLe = (a,b,c,d,p,q) => ap(use('mul_le_mul',a,b,c,d),[le(a,b),p],[le(c,d),q])
export const same = a => use('le_refl',a)
export const mono = (p,n,r,t,bound,proof) =>
  ap(use('within_mono',p,n,r,t),[W(p,n,r),bound],[le(r,t),proof])
export const flip = (p,n,r,proof) => mp(W(p,n,r),use('within_neg',p,n,r),proof)
export const scale = (p,n,r,t,proof) => mp(W(p,n,r),use('within_scale',p,n,r,t),proof)
export const rebase = (p,n,q,m,r,proof,identity='ring') =>
  ap(use('within_rebase',p,n,q,m,r),[eq(add(p,m),add(n,q)),identity],[W(p,n,r),proof])
export const sum = (a,b,r,c,d,t,l,h) =>
  ap(use('within_add',a,b,r,c,d,t),[W(a,b,r),l],[W(c,d,t),h])
export const absMul = (p,n,q,m,r,t,l,h) =>
  ap(use('within_mul',p,n,q,m,r,t),[W(p,n,r),l],[W(q,m,t),h])

lemma('within_neg',[p,n,r],imp(W(p,n,r),W(n,p,r)),intro(both(down(p,n,r),up(p,n,r))))
lemma('within_mass',[p,n],W(p,n,add(p,n)),both(witness(add(n,n)),witness(add(p,p))))
lemma('within_zero',[x],W(x,x,0),both(witness(0,'rfl'),witness(0,'rfl')))
const widen = (p,n,h) => leTrans(p,add(n,r),add(n,t),h,addLe(n,n,r,t,same(n)))
lemma('within_mono',[p,n,r,t],implies(W(p,n,r),le(r,t),W(p,n,t)),
  intros(2,both(widen(p,n,up(p,n,r)),widen(n,p,down(p,n,r)))))
const combine = (p,n,q,m,l,h) =>
  leTrans(add(p,q),add(add(n,r),add(m,t)),add(add(n,m),add(r,t)),
    addLe(p,add(n,r),q,add(m,t),l,h),
    leEq(add(add(n,r),add(m,t)),add(add(n,m),add(r,t))))
lemma('within_add',[p,n,r,q,m,t],implies(W(p,n,r),W(q,m,t),W(add(p,q),add(n,m),add(r,t))),
  intros(2,both(combine(p,n,q,m,up(p,n,r),up(q,m,t)),
    combine(n,p,m,q,down(p,n,r),down(q,m,t)))))
const scaled = (p,n,pr) =>
  leTrans(mul(p,t),mul(add(n,r),t),add(mul(n,t),mul(r,t)),
    mulLe(p,add(n,r),t,t,pr,same(t)),leEq(mul(add(n,r),t),add(mul(n,t),mul(r,t)),
      use('add_mul',n,r,t)))
lemma('within_scale',[p,n,r,t],imp(W(p,n,r),W(mul(p,t),mul(n,t),mul(r,t))),
  intro(both(scaled(p,n,up(p,n,r)),scaled(n,p,down(p,n,r)))))
const eqShift = (a,b,c,d) => eq(add(a,d),add(b,c))
lemma('bound_rebase',[a,b,c,d,r],implies(eqShift(a,b,c,d),le(a,add(b,r)),le(c,add(d,r))),
  intros(2,mp(le(add(c,b),add(add(d,r),b)),use('add_le_cancel',c,add(d,r),b),
    leTrans(add(c,b),add(a,d),add(add(d,r),b),
      leEq(add(c,b),add(a,d),via(add(b,c),use('add_comm',c,b),sym())),
      leTrans(add(a,d),add(add(b,r),d),add(add(d,r),b),
        addLe(a,add(b,r),d,d,'hyp',same(d)),leEq(add(add(b,r),d),add(add(d,r),b)))))))
lemma('within_rebase',[a,b,c,d,r],implies(eqShift(a,b,c,d),W(a,b,r),W(c,d,r)),
  intros(2,both(
    ap(use('bound_rebase',a,b,c,d,r),[eqShift(a,b,c,d)],[le(a,add(b,r)),up(a,b,r)]),
    ap(use('bound_rebase',b,a,d,c,r),[eqShift(b,a,d,c),sym()],[le(b,add(a,r)),down(a,b,r)]))))
lemma('within_triangle',[a,b,c,r,t],implies(W(a,b,r),W(b,c,t),W(a,c,add(r,t))),
  intros(2,rebase(add(a,b),add(b,c),a,c,add(r,t),sum(a,b,r,b,c,t))))
const product = (p,n,q,m) => add(mul(p,q),mul(n,m))
const P = product(p,n,q,m), N = product(n,p,q,m)
const tLe = mp(le(add(x,n),add(r,n)),use('add_le_cancel',x,r,n),
  leTrans(add(x,n),p,add(r,n),leEq(add(x,n),p,via(add(n,x),use('add_comm',x,n),'hyp')),
    leTrans(p,add(n,r),add(r,n),up(p,n,r),leEq(add(n,r),add(r,n),use('add_comm',n,r)))))
lemma('within_mul_nonneg',[p,n,q,m,r,t],
  implies(W(p,n,r),W(q,m,t),le(n,p),W(P,N,mul(r,t))),intros(3,
    gap(x,n,p,rebase(mul(q,x),mul(m,x),P,N,mul(r,t),
      mono(mul(q,x),mul(m,x),mul(t,x),mul(r,t),scale(q,m,t,x),
        leTrans(mul(t,x),mul(x,t),mul(r,t),leEq(mul(t,x),mul(x,t),use('mul_comm',t,x)),
          mulLe(x,r,t,t,tLe,same(t)))),rw(p,add(n,x),sym())))))
lemma('within_mul',[p,n,q,m,r,t],implies(W(p,n,r),W(q,m,t),W(P,N,mul(r,t))),
  intros(2,split(W(P,N,mul(r,t)),le(n,p),
    ap(use('within_mul_nonneg',p,n,q,m,r,t),[W(p,n,r)],[W(q,m,t)],[le(n,p)]),
    flip(N,P,mul(r,t),ap(use('within_mul_nonneg',n,p,q,m,r,t),
      [W(n,p,r),flip(p,n,r)],[W(q,m,t)],[le(p,n),mp(['not',le(n,p)],use('le_of_not_le',n,p))])))))
const corner = (p,n,i,j,r) => and(W(p,n,r),W(i,j,r))
const X = corner(p,n,i,j,r), Y = corner(q,m,x,y,t)
const reP = add(P,product(j,i,x,y)), reN = add(N,product(i,j,x,y))
const imP = add(product(p,n,x,y),product(i,j,q,m)), imN = add(product(n,p,x,y),product(j,i,q,m))
const rt = mul(r,t), radius = add(rt,rt)
const realBound = sum(P,N,rt,product(j,i,x,y),product(i,j,x,y),rt,
  absMul(p,n,q,m,r,t,left(W(i,j,r)),left(W(x,y,t))),
  flip(product(i,j,x,y),product(j,i,x,y),rt,
    absMul(i,j,x,y,r,t,right(W(p,n,r)),right(W(q,m,t)))))
const imagBound = sum(product(p,n,x,y),product(n,p,x,y),rt,product(i,j,q,m),product(j,i,q,m),rt,
  absMul(p,n,x,y,r,t,left(W(i,j,r)),right(W(q,m,t))),
  absMul(i,j,q,m,r,t,right(W(p,n,r)),left(W(x,y,t))))
lemma('complex_mul_bound',[p,n,i,j,q,m,x,y,r,t],
  implies(X,Y,corner(reP,reN,imP,imN,radius)),intros(2,both(realBound,imagBound)))
lemma('complex_add_bound',[p,n,i,j,q,m,x,y,r,t],
  implies(X,Y,corner(add(p,q),add(n,m),add(i,x),add(j,y),add(r,t))),
  intros(2,both(sum(p,n,r,q,m,t,left(W(i,j,r)),left(W(x,y,t))),
    sum(i,j,r,x,y,t,right(W(p,n,r)),right(W(q,m,t))))))

// Recover the signed rational comparison by clearing the positive scales.
// No positivity claim is made for a raw, unguarded denominator.
export const zeroNear = (a,b,d,r,u,k,pr,h) =>
  ap(use('near_zero',a,b,d,r,u,k),[W(a,b,r),pr],[le(mul(r,s(k)),mul(d,u)),h])
const raw = a => mul(add(mul(a,s(0)),mul(0,d)),s(k))
lemma('near_zero',[a,b,d,r,u,k],
  implies(W(a,b,r),le(mul(r,s(k)),mul(d,u)),W(raw(a),raw(b),mul(mul(d,s(0)),u))),
  intros(2,rebase(mul(a,s(k)),mul(b,s(k)),raw(a),raw(b),mul(mul(d,s(0)),u),
    mono(mul(a,s(k)),mul(b,s(k)),mul(r,s(k)),mul(mul(d,s(0)),u),scale(a,b,r,s(k)),
      rw(mul(d,s(0)),d,use('mul_one',d),'hyp')))))
lemma('rational_bound',[p,n,d,r,u,k],
  implies(W(p,n,r),le(mul(r,s(k)),mul(s(d),u)),['qnear',[p,n,d],[0,0,0],u,k]),
  intros(2,zeroNear(p,n,s(d),r,u,k)))

const prodWitness = ap(use('complex_mul_bound',p,n,i,j,q,m,x,y,r,t),[X],[Y])
const D = mul(s(d),s(e)), C = [p,n,i,j,d], B = [q,m,x,y,e], O = [0,0,0,0,0]
lemma('complex_product_enclosure',[p,n,i,j,q,m,x,y,d,e,r,t,u,k],
  implies(X,Y,le(mul(radius,s(k)),mul(D,u)),['cnear',['c*',C,B],O,u,k]),
  intros(3,both(zeroNear(reP,reN,D,radius,u,k,left(W(imP,imN,radius),prodWitness)),
    zeroNear(imP,imN,D,radius,u,k,right(W(reP,reN,radius),prodWitness)))))

const cross = (p,n,d,q,m,e) => add(mul(p,e),mul(m,d))
const L = cross(a,b,d,p,n,e), R = cross(b,a,d,n,p,e)
const V = cross(p,n,e,q,m,f), U = cross(n,p,e,m,q,f)
const H = cross(a,b,d,q,m,f), G = cross(b,a,d,m,q,f)
const common = mul(add(p,n),mul(d,f))
lemma('rational_chain_scaled',[a,b,d,p,n,e,q,m,f],
  implies(eq(L,R),eq(V,U),eq(mul(H,e),mul(G,e))),
  intros(2,mp(eq(add(common,mul(H,e)),add(common,mul(G,e))),
    use('add_left_cancel',mul(H,e),mul(G,e),common),
    via(add(mul(L,f),mul(V,d)),'ring',rw(L,R,'hyp',rw(V,U,'hyp'))))))
const qeq = (u,v) => ['qeq',u,v]
const A0 = [a,b,d], A1 = [p,n,e], A2 = [q,m,f]
lemma('rational_eq_trans',[a,b,d,p,n,e,q,m,f],
  implies(qeq(A0,A1),qeq(A1,A2),qeq(A0,A2)),
  intros(2,mp(eq(mul(cross(a,b,s(d),q,m,s(f)),s(e)),mul(cross(b,a,s(d),m,q,s(f)),s(e))),
    use('mul_cancel_pos',cross(a,b,s(d),q,m,s(f)),cross(b,a,s(d),m,q,s(f)),e),
    ap(use('rational_chain_scaled',a,b,s(d),p,n,s(e),q,m,s(f)),[qeq(A0,A1)],[qeq(A1,A2)]))))
lemma('rational_eq_refl',[a,b,d],qeq(A0,A0),'ring')
lemma('rational_eq_symm',[a,b,d,p,n,e],imp(qeq(A0,A1),qeq(A1,A0)),
  intro(via(cross(b,a,s(d),n,p,s(e)),'ring',cross(a,b,s(d),p,n,s(e)),sym(),'ring')))
lemma('rational_le_antisymm',[a,b,d,p,n,e],
  implies(['qle',A0,A1],['qle',A1,A0],qeq(A0,A1)),
  intros(2,ap(use('le_antisymm',cross(a,b,s(d),p,n,s(e)),cross(b,a,s(d),n,p,s(e))),
    [['qle',A0,A1]],
    [le(cross(b,a,s(d),n,p,s(e)),cross(a,b,s(d),p,n,s(e))),
      rw(cross(b,a,s(d),n,p,s(e)),cross(p,n,s(e),a,b,s(d)),'ring',
        rw(cross(a,b,s(d),p,n,s(e)),cross(n,p,s(e),b,a,s(d)),'ring','hyp'))])))
