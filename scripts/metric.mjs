// Algebra of errors with different denominators, and stability of products.
// All bounds are weak inequalities. No division algorithm or rounding oracle.
import { library, vars, add, mul, s, eq, le, neg, imp, implies, and, intro, intros,
  mp, ap, use, sym, rw, both, left, right, split } from './pa.mjs'
import { W, leTrans, leEq, mulLe, same, mono, flip, scale, rebase, sum, absMul } from './estimates.mjs'
const { rows,lemma } = library()
export {rows as metric}
const [a,b,c,d,e,f,p,m,q,n,x,y,r,t,u,v,k,i,j,g,h,l,w] =
  vars('a b c d e f p m q n x y r t u v k i j g h l w')
const S = s(c), ac = mul(a,S), bc = mul(b,S)
const reverse = mp(neg(le(a,b)),use('le_of_not_le',a,b))
lemma('mul_le_cancel_pos',[a,b,c],imp(le(ac,bc),le(a,b)),intro(split(le(a,b),le(a,b),'hyp',
  leEq(a,b,mp(eq(ac,bc),use('mul_cancel_pos',a,b,c),
    ap(use('le_antisymm',ac,bc),[le(ac,bc)],[le(bc,ac),mulLe(b,a,S,S,reverse,same(S))]))))))
const cancelSide = (a,b,h) =>
  mp(le(mul(a,S),mul(add(b,r),S)),use('mul_le_cancel_pos',a,add(b,r),c),
    rw(mul(add(b,r),S),add(mul(b,S),mul(r,S)),use('add_mul',b,r,S),h))
lemma('within_cancel_pos',[a,b,r,c],
  imp(W(ac,bc,mul(r,S)),W(a,b,r)),intro(both(
    cancelSide(a,b,left(le(bc,add(ac,mul(r,S))))),
    cancelSide(b,a,right(le(ac,add(bc,mul(r,S))))))))

const cross = (a,d,m,e) => add(mul(a,e),mul(m,d))
const L = cross(a,d,m,e), R = cross(b,d,p,e)
const V = cross(p,e,n,f), U = cross(m,e,q,f)
const H = cross(a,d,n,f), G = cross(b,d,q,f)
const LK = mul(L,k), RK = mul(R,k), VK = mul(V,k), UK = mul(U,k)
const HK = mul(H,k), GK = mul(G,k)
const A = mul(mul(d,e),r), B = mul(mul(e,f),t), C = mul(mul(d,f),add(r,t))
const sumRad = add(mul(A,f),mul(B,d))
const sumL = add(mul(LK,f),mul(VK,d)), sumR = add(mul(RK,f),mul(UK,d))
lemma('rational_triangle_scaled',[a,b,d,p,m,e,q,n,f,r,t,k],
  implies(W(LK,RK,A),W(VK,UK,B),W(mul(HK,e),mul(GK,e),mul(C,e))),
  intros(2,rebase(sumL,sumR,mul(HK,e),mul(GK,e),mul(C,e),
    mono(sumL,sumR,sumRad,mul(C,e),
      sum(mul(LK,f),mul(RK,f),mul(A,f),mul(VK,d),mul(UK,d),mul(B,d),
        scale(LK,RK,A,f),scale(VK,UK,B,d)),leEq(sumRad,mul(C,e))))))
const near = (x,y,r) => ['qnear',x,y,r,k]
const cnear = (x,y,r) => ['cnear',x,y,r,k]
const X = [a,b,d], Y = [p,m,e], Z = [q,n,f]
const leftSide = (a,m) => mul(cross(a,s(d),m,s(f)),s(k))
const E = mul(mul(s(d),s(f)),add(r,t))
const errL = leftSide(a,n), errR = leftSide(b,q)
lemma('rational_triangle',[a,b,d,p,m,e,q,n,f,r,t,k],
  implies(near(X,Y,r),near(Y,Z,t),near(X,Z,add(r,t))),
  intros(2,mp(W(mul(errL,s(e)),mul(errR,s(e)),mul(E,s(e))),
    use('within_cancel_pos',errL,errR,E,e),
    ap(use('rational_triangle_scaled',a,b,s(d),p,m,s(e),q,n,s(f),r,t,s(k)),
      [near(X,Y,r)],[near(Y,Z,t)]))))
const Xi = [i,j,d], Yi = [g,h,e], Zi = [l,w,f]
const Xc = [a,b,i,j,d], Yc = [p,m,g,h,e], Zc = [q,n,l,w,f]
const tri = (x,y,z,m1,m2) =>
  ap(use('rational_triangle',...x,...y,...z,r,t,k),[near(x,y,r),m1],[near(y,z,t),m2])
lemma('complex_triangle',[...Xc,...Yc,...Zc,r,t,k],
  implies(cnear(Xc,Yc,r),cnear(Yc,Zc,t),cnear(Xc,Zc,add(r,t))),
  intros(2,both(tri(X,Y,Z,left(near(Xi,Yi,r)),left(near(Yi,Zi,t))),
    tri(Xi,Yi,Zi,right(near(X,Y,r)),right(near(Y,Z,t))))))

// A and P differ by at most r, B and Q by at most t. Given bounds u
// on B and v on P, |AB-PQ| is at most r*u + v*t. No same-sign premise.
const times = (a,b,c,d) => add(mul(a,c),mul(b,d))
const change = (a,b,c,d,p,m,q,n) => add(times(a,b,c,d),times(m,p,q,n))
const delta = (a,b,p,m,r) => W(add(a,m),add(b,p),r)
const outRad = add(mul(r,u),mul(v,t))
const changeW = (a,b,c,d,p,m,q,n) =>
  W(change(a,b,c,d,p,m,q,n),change(b,a,c,d,m,p,q,n),outRad)
const prodArgs = [a,b,c,d,p,m,q,n]
const first = times(add(a,m),add(b,p),c,d), firstN = times(add(b,p),add(a,m),c,d)
const second = times(p,m,add(c,n),add(d,q)), secondN = times(m,p,add(c,n),add(d,q))
lemma('signed_product_error',[...prodArgs,r,t,u,v],
  implies(delta(a,b,p,m,r),delta(c,d,q,n,t),W(c,d,u),W(p,m,v),changeW(...prodArgs)),
  intros(4,rebase(add(first,second),add(firstN,secondN),change(...prodArgs),
    change(b,a,c,d,m,p,q,n),outRad,
    sum(first,firstN,mul(r,u),second,secondN,mul(v,t),
      absMul(add(a,m),add(b,p),c,d,r,u),absMul(p,m,add(c,n),add(d,q),v,t)))))

const ix = [i,j,g,h], iy = [l,w,x,y]
const firstAxis = [a,b,p,m], secondAxis = [c,d,q,n]
const deltaOf = ([a,b,p,m],t) => delta(a,b,p,m,t)
const baseOf = ([a,b,p,m],which,t) => which ? W(a,b,t) : W(p,m,t)
const axes = (f,x,y) => and(f(x),f(y))
const axR = x => deltaOf(x,r), axT = x => deltaOf(x,t)
const axU = x => baseOf(x,true,u), axV = x => baseOf(x,false,v)
const Xr = axes(axR,firstAxis,ix), Yt = axes(axT,secondAxis,iy)
const Yu = axes(axU,secondAxis,iy), Xv = axes(axV,firstAxis,ix)
function component(imX,imY) {
  const [A,X,lhs] = imX ? [ix,firstAxis,right] : [firstAxis,ix,left]
  const [B,Y,rhs] = imY ? [iy,secondAxis,right] : [secondAxis,iy,left]
  const [a,b,p,m] = A, [c,d,q,n] = B
  const args = [a,b,c,d,p,m,q,n]
  const proof = ap(use('signed_product_error',...args,r,t,u,v),
    [axR(A),lhs(axR(X))],[axT(B),rhs(axT(Y))],[axU(B),rhs(axU(Y))],[axV(A),lhs(axV(X))])
  return { pos:change(...args), neg:change(b,a,c,d,m,p,q,n), proof }
}
const rr = component(false,false), ii = component(true,true), ri = component(false,true), ir = component(true,false)
const combine = (x,y) => W(add(x.pos,y.pos),add(x.neg,y.neg),add(outRad,outRad))
const combineProof = (x,y) => sum(x.pos,x.neg,outRad,y.pos,y.neg,outRad,x.proof,y.proof)
const ni = {pos:ii.neg,neg:ii.pos,proof:flip(ii.pos,ii.neg,outRad,ii.proof)}
lemma('complex_product_error',[...firstAxis,...ix,...secondAxis,...iy,r,t,u,v],
  implies(Xr,Yt,Yu,Xv,and(combine(rr,ni),combine(ri,ir))),
  intros(4,both(combineProof(rr,ni),combineProof(ri,ir))))

// Distance zero agrees with the algebraic equality test. Positive scales
// cancel by order, so this remains true for unreduced fractions.
const ceq = (x,y) => ['ceq',x,y]
const qeq = (x,y) => ['qeq',x,y]
const qle = (x,y) => ['qle',x,y]
const LR = cross(a,s(d),m,s(e)), RL = cross(b,s(d),p,s(e))
const K = s(k), D = mul(s(d),s(e))
lemma('within_exact',[a,b],imp(W(a,b,0),eq(a,b)),
  intro(ap(use('le_antisymm',a,b),
    [le(a,b),leTrans(a,add(b,0),b,left(le(b,add(a,0))),leEq(add(b,0),b,['add0',b]))],
    [le(b,a),leTrans(b,add(a,0),a,right(le(a,add(b,0))),leEq(add(a,0),a,['add0',a]))])))
lemma('rational_near_exact',[...X,...Y,k],imp(near(X,Y,0),qeq(X,Y)),
  intro(mp(eq(mul(LR,K),mul(RL,K)),use('mul_cancel_pos',LR,RL,k),
    mp(W(mul(LR,K),mul(RL,K),0),use('within_exact',mul(LR,K),mul(RL,K)),
      mono(mul(LR,K),mul(RL,K),mul(D,0),0,'hyp',leEq(mul(D,0),0,['mul0',D]))))))
lemma('rational_near_of_eq',[...X,...Y,r,k],imp(qeq(X,Y),near(X,Y,r)),
  intro(rw(LR,RL,'hyp',mono(mul(RL,K),mul(RL,K),0,mul(D,r),
    use('within_zero',mul(RL,K)),use('zero_le',mul(D,r))))))
const swapped = (p,b) => mul(cross(p,s(e),b,s(d)),K)
lemma('rational_near_symm',[...X,...Y,r,k],imp(near(X,Y,r),near(Y,X,r)),
  intro(rebase(mul(RL,K),mul(LR,K),swapped(p,b),swapped(m,a),mul(mul(s(e),s(d)),r),
    rw(mul(s(e),s(d)),D,use('mul_comm',s(e),s(d)),flip(mul(LR,K),mul(RL,K),mul(D,r))),
    rw(cross(p,s(e),b,s(d)),RL,use('add_comm',mul(p,s(d)),mul(b,s(e))),
      rw(cross(m,s(e),a,s(d)),LR,use('add_comm',mul(m,s(d)),mul(a,s(e))),use('add_comm',mul(RL,K),mul(LR,K)))))))
lemma('rational_near_mono',[...X,...Y,r,t,k],
  implies(near(X,Y,r),le(r,t),near(X,Y,t)),
  intros(2,mono(mul(LR,K),mul(RL,K),mul(D,r),mul(D,t),'hyp',mulLe(D,D,r,t,same(D)))))
lemma('complex_eq_trans',[...Xc,...Yc,...Zc],implies(ceq(Xc,Yc),ceq(Yc,Zc),ceq(Xc,Zc)),
  intros(2,both(
    ap(use('rational_eq_trans',...X,...Y,...Z),[qeq(X,Y),left(qeq(Xi,Yi))],[qeq(Y,Z),left(qeq(Yi,Zi))]),
    ap(use('rational_eq_trans',...Xi,...Yi,...Zi),[qeq(Xi,Yi),right(qeq(X,Y))],[qeq(Yi,Zi),right(qeq(Y,Z))]))))
lemma('complex_near_exact',[...Xc,...Yc,k],imp(cnear(Xc,Yc,0),ceq(Xc,Yc)),
  intro(both(mp(near(X,Y,0),use('rational_near_exact',...X,...Y,k),left(near(Xi,Yi,0))),
    mp(near(Xi,Yi,0),use('rational_near_exact',...Xi,...Yi,k),right(near(X,Y,0))))))
lemma('complex_near_of_eq',[...Xc,...Yc,r,k],imp(ceq(Xc,Yc),cnear(Xc,Yc,r)),
  intro(both(mp(qeq(X,Y),use('rational_near_of_eq',...X,...Y,r,k),left(qeq(Xi,Yi))),
    mp(qeq(Xi,Yi),use('rational_near_of_eq',...Xi,...Yi,r,k),right(qeq(X,Y))))))
lemma('complex_near_symm',[...Xc,...Yc,r,k],imp(cnear(Xc,Yc,r),cnear(Yc,Xc,r)),
  intro(both(mp(near(X,Y,r),use('rational_near_symm',...X,...Y,r,k),left(near(Xi,Yi,r))),
    mp(near(Xi,Yi,r),use('rational_near_symm',...Xi,...Yi,r,k),right(near(X,Y,r))))))
const introduce = (a,b,c) => mulLe(a,b,c,c,'hyp',same(c))
const extra = mul(add(p,m),mul(d,f))
const plus = (a,b) => add(mul(b,e),a)
lemma('rational_le_chain_scaled',[...X,...Y,...Z],implies(le(L,R),le(V,U),le(mul(H,e),mul(G,e))),
  intros(2,mp(le(plus(extra,H),plus(extra,G)),use('add_le_cancel',mul(H,e),mul(G,e),extra),
    leTrans(plus(extra,H),add(mul(L,f),mul(V,d)),plus(extra,G),
      leEq(plus(extra,H),add(mul(L,f),mul(V,d))),
      leTrans(add(mul(L,f),mul(V,d)),add(mul(R,f),mul(U,d)),plus(extra,G),
        ap(use('add_le_add',mul(L,f),mul(R,f),mul(V,d),mul(U,d)),
          [le(mul(L,f),mul(R,f)),introduce(L,R,f)],[le(mul(V,d),mul(U,d)),introduce(V,U,d)]),
        leEq(add(mul(R,f),mul(U,d)),plus(extra,G)))))))
const J = cross(a,s(d),n,s(f)), T = cross(b,s(d),q,s(f))
lemma('rational_le_trans',[...X,...Y,...Z],implies(qle(X,Y),qle(Y,Z),qle(X,Z)),
  intros(2,mp(le(mul(J,s(e)),mul(T,s(e))),use('mul_le_cancel_pos',J,T,e),
    ap(use('rational_le_chain_scaled',a,b,s(d),p,m,s(e),q,n,s(f)),[qle(X,Y)],[qle(Y,Z)]))))
