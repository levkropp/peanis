load "peanisSharedRulesTheory";
(* One top-level evaluation: a failed check cannot subsequently print PASS. *)
val _ = let
  fun audit (name,th) =
    let val (oracles,axioms)=Tag.dest_tag (Thm.tag th) in
      print (name ^ " hypotheses=" ^ Int.toString (length (hyp th)) ^
             " tags=[" ^ String.concatWith "," oracles ^ "] axioms=[" ^
             String.concatWith "," axioms ^ "]\n");
      if null(hyp th) andalso
         List.all (fn x => x = "DISK_THM") oracles andalso null axioms
      then () else raise Fail ("unexpected hypothesis, oracle, or axiom: "^name)
    end
  val ths = [
    ("check_sound",peanisPaTheory.check_sound),
    ("accept_sound",peanisPaTheory.accept_sound),
    ("verify_sound",peanisWireTheory.verify_sound),
    ("decode_length",peanisWireTheory.decode_length),
    ("bytes_sound",peanisBytesTheory.bytes_sound),
    ("derives_valid",peanisSemTheory.derives_valid),
    ("accepted_nat_valid",peanisSemTheory.accepted_nat_valid),
    ("bytes_nat_valid",peanisEndTheory.bytes_nat_valid),
    ("against_sound",peanisTargetTheory.against_sound),
    ("wrong_target_rejected",peanisTargetTheory.wrong_target_rejected),
    ("exact_authorized_rows",peanisTargetTheory.exact_authorized_rows),
    ("select_fast_exact",peanisFastTheory.select_fast_exact),
    ("verify_fast_exact",peanisFastTheory.verify_fast_exact),
    ("decimal_canonical",peanisLexProofTheory.decimal_canonical),
    ("parse_stream_final_lf",peanisLexProofTheory.parse_stream_final_lf),
    ("verify_generic_exact",peanisGenericTheory.verify_generic_exact),
    ("generic_authorized_sound",peanisGenericTheory.generic_authorized_sound),
    ("generic_host_sound",peanisGenericTheory.generic_host_sound),
    ("rows_acceptance_exact",peanisEquivTheory.rows_acceptance_exact),
    ("bytes_acceptance_exact",peanisEquivTheory.bytes_acceptance_exact),
    ("authorized_bytes_acceptance_exact",peanisEquivTheory.authorized_bytes_acceptance_exact),
    ("shared_check_exact",peanisSharedRulesTheory.shared_check_exact),
    ("shared_accept_exact",peanisSharedRulesTheory.shared_accept_exact),
    ("shared_check_fn_exact",peanisSharedRulesTheory.shared_check_fn_exact),
    ("shared_accept_fn_exact",peanisSharedRulesTheory.shared_accept_fn_exact),
    ("authorized_shared_decision_exact",peanisSharedRulesTheory.authorized_shared_decision_exact)]
  val _ = List.app audit ths
  in print "PASS actual HOL4 model and shared-rule equivalence audit\n" end;
