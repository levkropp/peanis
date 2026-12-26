(* Kernel-proved evaluation of actual emitted reflexivity bytes, via the
   existing HOL parser equations; no host-decoder theorem is assumed. *)
load "peanisGenericTheory";
open peanisGenericTheory peanisBytesTheory peanisWireTheory peanisPaTheory;
val _ = let
val num = numSyntax.mk_numeral o Arbnum.fromInt;
fun literal bs = listSyntax.mk_list (List.map num bs,numSyntax.num);
fun readBytes path = let
  val stream=BinIO.openIn path val bytes=BinIO.inputAll stream val _=BinIO.closeIn stream
  in List.tabulate(Word8Vector.length bytes,fn i=>Word8.toInt(Word8Vector.sub(bytes,i))) end;
fun audit name th = let val (oracles,axioms)=Tag.dest_tag(Thm.tag th)
  in if null(hyp th) andalso List.all(fn x=>x="DISK_THM") oracles andalso null axioms
     then print(name^" hypotheses=0 tags=["^String.concatWith "," oracles^"] axioms=[]\n")
     else raise Fail ("unexpected hypothesis/oracle/axiom "^name) end;
fun split_proof inp =
  if listSyntax.is_nil inp then EVAL(mk_comb(``split_space``,inp)) else
  let val (_,tail)=listSyntax.dest_cons inp
      val rest=split_proof tail
      val unfolded=ONCE_REWRITE_CONV [split_space_def] (mk_comb(``split_space``,inp))
  in TRANS (PURE_REWRITE_RULE [rest] unfolded) (EVAL(rhs(concl(PURE_REWRITE_RULE [rest] unfolded)))) end;
fun lineSplit bytes = let
  fun go [] _ _=raise Fail "missing LF"
    | go (10::xs) row rows=if null xs then List.rev ((List.rev (10::row))::rows)
       else go xs [] (List.rev (10::row)::rows)
    | go (x::xs) row rows=go xs (x::row) rows
  in go bytes [] [] end;
val parse_cert_parts = Q.prove(
  `!h l hdr cnt n b nodes t ti pr pi.
  take_line h = SOME (l,[]) /\
  split_space l = [hdr;cnt] /\
  hdr = [77;49;50;45;67;79;78;83;84;82;85;67;84;79;82;45;49] /\
  decimal cnt = SOME n /\ n <= 2000000 /\
  parse_rows n b = SOME (nodes,[]) /\
  parse_root 84 t = SOME (ti,[]) /\
  parse_root 80 pr = SOME (pi,[]) /\ ti < n /\ pi < n ==>
  parse_stream (h ++ (b ++ (t ++ pr))) = SOME (nodes,ti,pi)`,
  rpt strip_tac >>
  qspecl_then [`h`,`l`,`[]`,`b ++ (t ++ pr)`] mp_tac take_line_append >>
  qspecl_then [`n`,`b`,`nodes`,`[]`,`t ++ pr`] mp_tac parse_rows_append >>
  qspecl_then [`84`,`t`,`ti`,`[]`,`pr`] mp_tac parse_root_append >>
  simp [parse_stream_def]);
val root=valOf(OS.Process.getEnv "PEANIS_WIRE_FIXTURES");
val b=readBytes(root^"/reflexivity.proof");
val lines=lineSplit b;
val n=length lines-3;
val [t,pr]=List.drop(lines,n+1);
val h=hd lines;
val rowbytes=List.concat(List.take(tl lines,n));
val _=print "actual parser: evaluate small header line\n";
val hth=EVAL(mk_comb(``take_line``,literal h));
val l= fst(pairSyntax.dest_pair(rand(rhs(concl hth))));
val sth=split_proof l;
val [hdr,cnt]=fst(listSyntax.dest_list(rhs(concl sth)));
val dth=EVAL(mk_comb(``decimal``,cnt));
val _=print "actual parser: evaluate ten row body\n";
val rth=EVAL(list_mk_comb(``parse_rows``,[num n,literal rowbytes]));
val nodes=fst(pairSyntax.dest_pair(rand(rhs(concl rth))));
val _=print "actual parser: evaluate roots\n";
val tth=EVAL(list_mk_comb(``parse_root``,[num 84,literal t]));
val pth=EVAL(list_mk_comb(``parse_root``,[num 80,literal pr]));
val ti=fst(pairSyntax.dest_pair(rand(rhs(concl tth))));
val pi=fst(pairSyntax.dest_pair(rand(rhs(concl pth))));
val inst=SPECL [literal h,l,hdr,cnt,num n,literal rowbytes,nodes,literal t,ti,literal pr,pi] parse_cert_parts;
val premise=strip_conj(fst(dest_imp(concl inst)));
fun cert g =
  if aconv (concl hth) g then hth
  else if aconv (concl sth) g then sth
  else if aconv (concl dth) g then dth
  else if aconv (concl rth) g then rth
  else if aconv (concl tth) g then tth
  else if aconv (concl pth) g then pth
  else prove(g,EVAL_TAC);
val exact= MATCH_MP inst (LIST_CONJ(List.map cert premise));
val eq=EVAL(rand(lhs(concl exact)));
val exact_bytes=PURE_REWRITE_RULE [eq] exact;
val _=if aconv (rand(lhs(concl exact_bytes))) (literal b) then audit "actual certificate byte parse" exact_bytes
   else raise Fail "literal byte mismatch";
val _=print_thm exact_bytes;
val _=print "PASS exact emitted reflexivity HOL certificate parser\n";
val parse_auth_parts = Q.prove(
  `!h l cnt n b nodes t ti.
  take_line h = SOME (l,[]) /\
  split_space l = [[77;49;50;45;84;65;82;71;69;84;45;49];cnt] /\
  decimal cnt = SOME n /\ n <= 2000000 /\
  parse_rows n b = SOME (nodes,[]) /\ target_nodes_ok nodes /\
  parse_root 84 t = SOME (ti,[]) /\ ti < n ==>
  parse_target_stream (h ++ (b ++ t)) = target_root nodes ti`,
  rpt strip_tac >>
  qspecl_then [`h`,`l`,`[]`,`b ++ t`] mp_tac take_line_append >>
  qspecl_then [`n`,`b`,`nodes`,`[]`,`t`] mp_tac parse_rows_append >>
  simp [parse_target_stream_def,parse_target_prefix_def]);
val a=readBytes(root^"/reflexivity.authority");
val authlines=lineSplit a;
val na=length authlines-2;
val ah=hd authlines;
val ar=List.concat(List.take(tl authlines,na));
val atr=List.last authlines;
val ahth=EVAL(mk_comb(``take_line``,literal ah));
val al=fst(pairSyntax.dest_pair(rand(rhs(concl ahth))));
val asth=split_proof al;
val [ahdr,acnt]=fst(listSyntax.dest_list(rhs(concl asth)));
val adth=EVAL(mk_comb(``decimal``,acnt));
val arth=EVAL(list_mk_comb(``parse_rows``,[num na,literal ar]));
val anodes=fst(pairSyntax.dest_pair(rand(rhs(concl arth))));
val atth=EVAL(list_mk_comb(``parse_root``,[num 84,literal atr]));
val ati=fst(pairSyntax.dest_pair(rand(rhs(concl atth))));
val ainst=SPECL [literal ah,al,acnt,num na,literal ar,anodes,literal atr,ati] parse_auth_parts;
val apremise=strip_conj(fst(dest_imp(concl ainst)));
fun acert g =
  if aconv (concl ahth) g then ahth
  else if aconv (concl asth) g then asth
  else if aconv (concl adth) g then adth
  else if aconv (concl arth) g then arth
  else if aconv (concl atth) g then atth
  else prove(g,EVAL_TAC);
val aexact=MATCH_MP ainst (LIST_CONJ(List.map acert apremise));
val aeq=EVAL(rand(lhs(concl aexact)));
val aexact_bytes=PURE_REWRITE_RULE [aeq] aexact;
val _=if aconv (rand(lhs(concl aexact_bytes))) (literal a) then audit "actual authority byte parse" aexact_bytes
   else raise Fail "authority literal byte mismatch";
val aroot=EVAL(rhs(concl aexact_bytes));
val aroot_exact=TRANS aexact_bytes aroot;
val expected=rand(rhs(concl aroot_exact));
val _=if aconv expected ``PEq PZero PZero`` then audit "exact authority root and formula" aroot_exact else raise Fail "wrong decoded target";
val sth=EVAL(list_mk_comb(``select``,[nodes,ti,pi]));
val _=if aconv (rhs(concl sth)) ``SOME (PEq PZero PZero,PLaw(PRefl PZero))``
   then audit "exact selected target and primitive certificate" sth else raise Fail "wrong selected roots";
val gth=SIMP_RULE (srw_ss()) [peanisFastTheory.verify_fast_exact,peanisTargetTheory.verify_against_def,
  exact_bytes,sth] (MATCH_MP (SPECL [literal a,expected,literal b] verify_generic_exact) aroot_exact);
val acceptth=EVAL(rhs(concl gth));
val gexact=TRANS gth acceptth;
val _=if aconv (rhs(concl gexact)) boolSyntax.T then audit "exact generic HOL acceptance" gexact else raise Fail "HOL rejected";
val _=print_thm gexact;
in print "PASS exact emitted reflexivity HOL authority, certificate parser, and acceptance\n" end;
