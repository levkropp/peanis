load "peanisTextIOASTTheory";
open HolKernel Parse boolLib bossLib peanisPaTheory peanisGenericTheory peanisFastTheory peanisTargetTheory;
val _ = new_theory "peanisSharedReload";
(* Generated from the same rule AST; no cached result is trusted as a new theorem. *)
val shared_check_def = Define `  (shared_check PHole g goal = (F)) /\
  (shared_check PHyp g goal = (MEM goal g)) /\
  (shared_check (PLaw l) g goal = (goal = (claim l))) /\
  (shared_check (PIntro d) g goal = ((case goal of PImp a b => first a /\ shared_check d (a::g) b | _ => F))) /\
  (shared_check (PApp a f x) g goal = (first a /\ shared_check f g (PImp a goal) /\ shared_check x g a)) /\
  (shared_check (PDne d) g goal = (shared_check d g (neg (neg goal)))) /\
  (shared_check (PGenN d) g goal = ((case goal of PAllN p => shared_check d (MAP upN g) p | _ => F))) /\
  (shared_check (PGenS d) g goal = (F)) /\
  (shared_check (PSpecN p t d) g goal = (first p /\ goal = (atN p t) /\ shared_check d g (PAllN p))) /\
  (shared_check (PSpecS p i d) g goal = (F)) /\
  (shared_check (PSubst p a b e d) g goal = (first p /\ goal = (atN p b) /\ shared_check e g (PEq a b) /\ shared_check d g (atN p a))) /\
  (shared_check (PInd p) g goal = (first p /\ arith p /\ goal = (inductionAx p))) /\
  (shared_check (PComp p) g goal = (F))`;
val shared_accept_def = Define `  shared_accept goal d <=> fscoped goal 0 0 /\ first goal /\ shared_check d [] goal`;
val shared_check_exact = Q.prove(`!d g goal. shared_check d g goal = check d g goal`,
  Induct >> rw [shared_check_def,check_def,AllCaseEqs()] >>
  (TRY (Cases_on `goal` >> fs []))
);
val shared_accept_exact = Q.prove(`!goal d. shared_accept goal d = accept goal d`,
  simp [shared_accept_def,accept_def,shared_check_exact]
);
val shared_check_fn_exact = Q.prove(`shared_check = check`,
  simp [FUN_EQ_THM,shared_check_exact]
);
val shared_accept_fn_exact = Q.prove(`shared_accept = accept`,
  simp [FUN_EQ_THM,shared_accept_exact]
);
val shared_check_certificate = REWRITE_RULE [GSYM shared_check_fn_exact] peanisTextCoreTheory.check_certificate;
val shared_accept_certificate = REWRITE_RULE [GSYM shared_accept_fn_exact] peanisTextCoreTheory.accept_certificate;
val _ = let
  fun audit (name,th) = let val (tags,axs)=Tag.dest_tag(Thm.tag th) in
    print(name^" hypotheses="^Int.toString(length(hyp th))^" tags=["^String.concatWith "," tags^"] axioms=["^String.concatWith "," axs^"]\n");
    if null(hyp th) andalso null axs andalso List.all(fn x=>x="DISK_THM") tags then () else raise Fail name end
  val _ = if can (find_term (fn t=>same_const t ``shared_check``)) (concl shared_check_certificate) andalso
     can (find_term (fn t=>same_const t ``shared_accept``)) (concl shared_accept_certificate)
    then () else raise Fail "rewritten checker missing shared function"
  val _ = List.app audit [
    ("shared_check_fn_exact",shared_check_fn_exact),("shared_accept_fn_exact",shared_accept_fn_exact),
    ("check_certificate",peanisTextCoreTheory.check_certificate),("accept_certificate",peanisTextCoreTheory.accept_certificate),
    ("shared_check_certificate",shared_check_certificate),("shared_accept_certificate",shared_accept_certificate),
    ("record_text_certificate",peanisTextCoreTheory.record_text_certificate),("pa_main_spec",peanisTextIOSpecTheory.pa_main_spec),
    ("io_declaration_state",peanisTextIOASTTheory.io_declaration_state),("io_program_parser_input",peanisTextIOASTTheory.io_program_parser_input),
    ("record_text_bytes",peanisRecordTextTheory.record_text_bytes),("generic_host_sound",peanisGenericTheory.generic_host_sound),
    ("inputAllFrom_NONE_spec",TextIOProofTheory.inputAllFrom_NONE_spec),("print_spec",TextIOProofTheory.print_spec)]
  val _ = print_thm shared_check_certificate
  val _ = print_thm shared_accept_certificate
  in print "\nPASS actual CakeML shared-rule translation and TextIO proof reload\n" end;
(* No export_theory: this checkpoint reload does not modify its disk theories. *)
