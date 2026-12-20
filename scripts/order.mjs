import { library, vars, add, mul, s, eq, le, lt, pair, neg, and, imp, implies,
  all, ex, gen, intro, intros, induction, mp, ap, use, have, via, sym, rw, congr,
  absurd, witness, gap, obtain, spec, split, both } from './pa.mjs'

const {rows,lemma} = library()
export { rows as order }
const [a,b,c,d,x,y,t,u] = vars('a b c d x y t u')
const add0 = t => ['add0',t]
const leTrans = (a,b,c,p,q) => ap(use('le_trans',a,b,c),[le(a,b),p],[le(b,c),q])
const mulLe = (a,b,c,d,p,q) => ap(use('mul_le_mul',a,b,c,d),[le(a,b),p],[le(c,d),q])
const addLe = (a,b,c,d,p,q) => ap(use('add_le_add',a,b,c,d),[le(a,b),p],[le(c,d),q])
const same = a => use('le_refl',a)
const cancel = (a,b,c,d) => mp(eq(add(c,a),add(c,b)),use('add_left_cancel',a,b,c),d)
const nonzero = (a,d) => mp(eq(s(a),0),['nz',a],d)
const pred = a => mp(neg(eq(a,0)),use('pred_exists',a))
const strict = (a,b,p,q) => ap(use('lt_of_le_ne',a,b),[le(a,b),p],[neg(eq(a,b)),q])

lemma('le_refl',[a],le(a,a),witness(0,add0(a)))
lemma('zero_le',[a],le(0,a),witness(a,use('zero_add',a)))
lemma('le_add_right',[a,b],le(a,add(a,b)),witness(b,'rfl'))
lemma('le_add_left',[a,b],le(b,add(a,b)),witness(a,use('add_comm',b,a)))
lemma('le_succ',[a],le(a,s(a)),witness(1))
lemma('le_of_eq',[a,b],imp(eq(a,b),le(a,b)),intro(witness(0,via(a,add0(a),'hyp'))))
lemma('le_trans',[a,b,c],implies(le(a,b),le(b,c),le(a,c)),
  intros(2,gap(x,a,b,gap(y,b,c,witness(add(x,y),
    rw(c,add(b,y),sym(),rw(b,add(a,x),sym())))))))
lemma('add_le_add',[a,b,c,d],implies(le(a,b),le(c,d),le(add(a,c),add(b,d))),
  intros(2,gap(x,a,b,gap(y,c,d,witness(add(x,y),
    rw(b,add(a,x),sym(),rw(d,add(c,y),sym())))))))
lemma('mul_le_mul',[a,b,c,d],implies(le(a,b),le(c,d),le(mul(a,c),mul(b,d))),
  intros(2,gap(x,a,b,gap(y,c,d,witness(add(mul(x,c),mul(b,y)),
    rw(b,add(a,x),sym(),rw(d,add(c,y),sym())))))))
lemma('add_le_cancel',[a,b,c],imp(le(add(a,c),add(b,c)),le(a,b)),
  intro(gap(x,add(a,c),add(b,c),witness(x,
    mp(eq(add(add(a,x),c),add(b,c)),use('add_right_cancel',add(a,x),b,c),
      via(add(add(a,c),x),'ring','hyp'))))))
lemma('succ_le_succ',[a,b],imp(le(a,b),le(s(a),s(b))),
  intro(gap(x,a,b,witness(x,rw(b,add(a,x),sym())))))
lemma('lt_irrefl',[a],neg(lt(a,a)),intro(gap(x,s(a),a,
  nonzero(x,cancel(s(x),0,a,via(add(s(a),x),'ring',a,'hyp',sym(add0(a))))))))
lemma('lt_ne',[a,b],imp(lt(a,b),neg(eq(a,b))),
  intros(2,mp(lt(a,a),use('lt_irrefl',a),
    leTrans(s(a),b,a,'hyp',mp(eq(b,a),use('le_of_eq',b,a),sym())))))
lemma('pred_exists',[],all(a,imp(neg(eq(a,0)),ex(x,eq(a,s(x))))),
  induction(a,intro(absurd(mp(eq(0,0),'hyp','rfl'))),intro(witness(a,'rfl'))))
const stepGoal = le(b,s(a))
const prev = imp(neg(le(a,u)),le(u,a))
lemma('le_of_not_le',[],all(a,all(b,imp(neg(le(a,b)),le(b,a)))),
  induction(a,gen(b,intro(absurd(mp(le(0,b),'hyp',use('zero_le',b))))),
    gen(b,intro(split(stepGoal,eq(b,0),
      rw(b,0,'hyp',use('zero_le',s(a))),
      obtain(x,eq(b,s(x)),pred(b),
        rw(b,s(x),'hyp',mp(le(x,a),use('succ_le_succ',x,a),
          mp(neg(le(a,x)),spec(u,prev,x),
            intro(mp(le(s(a),b),'hyp',rw(b,s(x),'hyp',
              mp(le(a,x),use('succ_le_succ',a,x))))))))))))))
lemma('lt_of_le_ne',[a,b],implies(le(a,b),neg(eq(a,b)),lt(a,b)),
  intros(2,gap(x,a,b,split(lt(a,b),eq(x,0),
    absurd(mp(eq(a,b),'hyp',via(add(a,x),rw(x,0,'hyp'),'hyp'))),
    obtain(y,eq(x,s(y)),pred(x),
      witness(y,rw(b,add(a,x),sym(),rw(x,s(y),'hyp'))))))))
lemma('le_antisymm',[a,b],implies(le(a,b),le(b,a),eq(a,b)),intros(2,
  ['dne',intro(mp(lt(a,a),use('lt_irrefl',a),leTrans(s(a),b,a,strict(a,b),'hyp')))]))
lemma('sum_eq_zero',[a],all(b,imp(eq(add(a,b),0),eq(b,0))),
  induction(b,intro('rfl'),intro(absurd(nonzero(add(a,b),
    via(add(a,s(b)),sym(['addS',a,b]),'hyp'))))))
const ac = mul(a,s(c)), bc = mul(b,s(c)), xc = mul(x,s(c))
const cancelProof = cancel(xc,0,ac,via(mul(add(a,x),s(c)),'ring',
  bc,congr(t,mul(t,s(c)),add(a,x),b),ac,sym(),sym(add0(ac))))
lemma('mul_cancel_ordered',[a,b,c],implies(le(a,b),eq(ac,bc),eq(a,b)),intros(2,
  gap(x,a,b,have(eq(xc,0),cancelProof,
    have(eq(x,0),mp(eq(add(mul(x,c),x),0),use('sum_eq_zero',mul(x,c),x),
      via(xc,sym(['mulS',x,c]),'hyp')),
      via(add(a,x),rw(x,0,'hyp'),'hyp'))))))
lemma('mul_cancel_pos',[a,b,c],imp(eq(ac,bc),eq(a,b)),intro(split(eq(a,b),le(a,b),
  ap(use('mul_cancel_ordered',a,b,c),[le(a,b)],[eq(ac,bc)]),
  sym(ap(use('mul_cancel_ordered',b,a,c),
    [le(b,a),mp(neg(le(a,b)),use('le_of_not_le',a,b))],[eq(bc,ac),sym()])))))

const A = add(a,b), B = add(c,d), A2 = mul(A,A), B2 = mul(B,B)
const P = pair(a,b), Q = pair(c,d)
lemma('pair_strict',[a,b,c,d],imp(lt(A,B),lt(P,Q)),intro(
  leTrans(s(P),s(add(A2,A)),Q,
    mp(le(P,add(A2,A)),use('succ_le_succ',P,add(A2,A)),
      addLe(A2,A2,a,A,same(A2),use('le_add_right',a,b))),
    leTrans(s(add(A2,A)),mul(s(A),s(A)),Q,witness(A),
      leTrans(mul(s(A),s(A)),B2,Q,mulLe(s(A),B,s(A),B),use('le_add_right',B2,c))))))
const collide = (a,b,c,d,h,k,u) => {
  const A = add(a,b), B = add(c,d), P = pair(a,b), Q = pair(c,d)
  return mp(eq(P,Q),mp(lt(P,Q),use('lt_ne',P,Q),
    mp(lt(A,B),use('pair_strict',a,b,c,d),strict(A,B,h,k))),u)
}
lemma('pair_sum',[a,b,c,d],imp(eq(P,Q),eq(A,B)),intro(['dne',intro(
  split('bot',le(A,B),collide(a,b,c,d),collide(c,d,a,b,
    mp(neg(le(A,B)),use('le_of_not_le',A,B)),intro(mp(eq(A,B),'hyp',sym())),sym())))]))
lemma('pair_inj',[a,b,c,d],imp(eq(P,Q),and(eq(a,c),eq(b,d))),intro(
  have(eq(A,B),mp(eq(P,Q),use('pair_sum',a,b,c,d)),
    have(eq(a,c),cancel(a,c,A2,via(Q,'hyp',rw(B,A,sym(),'rfl'))),
      both('hyp', cancel(b,d,a,via(B,'hyp',rw(c,a,sym(),'rfl'))))))))
