load "peanisApplicationEquivTheory";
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
  val _ = List.app audit [
    ("record_text_certificate",peanisTextCoreTheory.record_text_certificate),
    ("check_certificate",peanisTextCoreTheory.check_certificate),
    ("accept_certificate",peanisTextCoreTheory.accept_certificate),
    ("shared_check_certificate",peanisApplicationEquivTheory.shared_check_certificate),
    ("shared_accept_certificate",peanisApplicationEquivTheory.shared_accept_certificate),
    ("pa_main_spec",peanisTextIOSpecTheory.pa_main_spec),
    ("io_declaration_state",peanisTextIOASTTheory.io_declaration_state),
    ("io_program_parser_input",peanisTextIOASTTheory.io_program_parser_input),
    ("record_text_bytes",peanisRecordTextTheory.record_text_bytes),
    ("generic_host_sound",peanisGenericTheory.generic_host_sound),
    ("inputAllFrom_NONE_spec",TextIOProofTheory.inputAllFrom_NONE_spec),
    ("print_spec",TextIOProofTheory.print_spec)]
  val _ = print_thm peanisTextIOSpecTheory.pa_main_spec
  in print "\nPASS actual application TextIO source proof audit\n" end;
