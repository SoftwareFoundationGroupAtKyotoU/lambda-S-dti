open Format
open Lambda_S_dti

let rec repl ppf lexbuf states ~config ~state =
  flush stderr; flush stdout;
  if lexbuf.Lexing.lex_curr_p.pos_fname = "" then fprintf std_formatter "# @?";
  let state, states = 
    begin try 
      let cc_state, _ =
        state 
        |> Pipeline.parse ppf lexbuf
        |> Pipeline.typing_ITGL ppf
        |> Pipeline.translate_to_CC ppf ~config ~bench_ppf:Utils.Format.empty_formatter ~bench:0
      in
      if config.compile then
        let states = cc_state :: states in
        (* Compilation *)
        try 
          let _ = 
            Pipeline.bundle_states_CC states
            |> Pipeline.kNorm_funs ppf ~config
            |> Pipeline.closure ppf ~config
            |> Pipeline.toC ppf ~config ~bench:0
            |> Runner.build_run ~config
          in
          fprintf ppf "@.";
          Pipeline.init_state () ~config, []
          (* TODO: ファイルモードのとき，プログラムがきちんと書れていなくてもコンパイルが通ることがある (ex: bad.ml) *)
        with Pipeline.Not_Exp -> Pipeline.fresh_program cc_state, states
      else
        (* Evaluation *)
        let state, _, _ = 
          cc_state
          |> Pipeline.eval ppf std_formatter ~config
        in
        Pipeline.fresh_program state, []
    with
    | Parser.Error -> (* Menhir *)
      let token = Lexing.lexeme lexbuf in
      fprintf err_formatter "Parser.Error: unexpected token %s@." token;
      Utils.Lexing.flush_input lexbuf;
      state, states
    | Type_env.Parser_bug message ->
      fprintf err_formatter "Parser_bug: %s@." message;
      Utils.Lexing.flush_input lexbuf;
      state, states
    | Typing.Type_error message ->
      fprintf err_formatter "Type_error: %s@." message;
      state, states
    | Syntax.Blame (r, p) -> 
      begin match p with
      | Pos -> fprintf err_formatter "Blame on the expression side:\n%a@." Utils.Error.pp_range r
      | Neg -> fprintf err_formatter "Blame on the environment side:\n%a@." Utils.Error.pp_range r
      end;
      if config.file <> None then raise (Stdlib.Stdlib_exit 1);
      state, states
    | Failure message ->
      fprintf err_formatter "Failure: %s@." message;
      Utils.Lexing.flush_input lexbuf;
      state, states
    end
  in
  repl ppf lexbuf states ~config ~state

let start file ~(config:Config.t) =
  let ppf = if config.debug then err_formatter else Utils.Format.empty_formatter in
  let channel, lexbuf = Pipeline.lex ppf file in
  let state = Pipeline.init_state () ~config in
  try
    repl ppf lexbuf [] ~config ~state
  with
    | Lexer.Eof ->
      (* Exiting normally *)
      (* print_debug "end of file\n"; *)
      close_in channel
    | Stdlib.Stdlib_exit i ->
      (* Exiting with the status code *)
      close_in channel;
      exit i
    | e ->
      (* Unexpected error occurs, close the opened channel *)
      close_in_noerr channel;
      raise e

let () =
  let program = Sys.argv.(0) in
  let usage =
    "Interpreter of the ITGL with dynamic type inference\n" ^
    asprintf "Usage: %s <options> [file]\n" program ^
    "Options: "
  in
  let file_ref = ref None in
  let debug_ref = ref false in
  let alt_ref = ref false in
  let compile_ref = ref false in
  let intoB_ref = ref false in
  let eager_ref = ref false in
  let monotonic_ref = ref true in
  let tvs_opt_ref = ref true in
  let hash_ref = ref false in
  let static_ref = ref false in
  let opt_level_ref = ref "-O3" in
  let options = Arg.align [
      ("-d", Arg.Unit (fun () -> debug_ref := true), " Enable debug mode");
      ("-a", Arg.Unit (fun () -> alt_ref := true), " Use alternative translation");
      ("-c", Arg.Unit (fun () -> compile_ref := true), " Compile the program to C code");
      ("-b", Arg.Unit (fun () -> intoB_ref := true), " Translate into LB");
      ("-e", Arg.Unit (fun () -> eager_ref := true), " Eager list coercion-/cast-composition");
      ("--non_monotonic", Arg.Unit (fun () -> monotonic_ref := false), " monotonic reference off");
      ("--tvs_opt_off", Arg.Unit (fun () -> tvs_opt_ref := false), " turn off the optimize for unused tvs");
      ("-h", Arg.Unit (fun () -> hash_ref := true), " hash-consing / compose-memo on");
      ("--static", Arg.Unit (fun () -> static_ref := true), " Evaluate or compile only fully statically program");
      ("-O0", Arg.Unit (fun () -> opt_level_ref := "-O0"), " clang optimization level -O0");
      ("-O1", Arg.Unit (fun () -> opt_level_ref := "-O1"), " clang optimization level -O1");
      ("-O2", Arg.Unit (fun () -> opt_level_ref := "-O2"), " clang optimization level -O2");
      ("-O3", Arg.Unit (fun () -> opt_level_ref := "-O3"), " clang optimization level -O3 (default)");
      ("-Os", Arg.Unit (fun () -> opt_level_ref := "-Os"), " clang optimization level -Os");
      ("-Oz", Arg.Unit (fun () -> opt_level_ref := "-Oz"), " clang optimization level -Oz");
      ("-Ofast", Arg.Unit (fun () -> opt_level_ref := "-Ofast"), " clang optimization level -Ofast");
    ]
  in
  let parse_argv arg = match !file_ref with
  | None -> file_ref := Some arg
  | Some _ -> raise @@ Arg.Bad "error: only one file can be specified"
  in
  Arg.parse options parse_argv usage;
  let config = Config.create 
    ~debug:!debug_ref
    ~alt:!alt_ref
    ~compile:!compile_ref
    ~intoB:!intoB_ref
    ~eager:!eager_ref
    ~monotonic:!monotonic_ref
    ~tvs_opt:(!tvs_opt_ref && !compile_ref)
    ~hash:!hash_ref
    ~static:!static_ref
    ~opt_level:!opt_level_ref
    ~file:!file_ref
    ()
  in
  if !compile_ref then Resources.find_root_dir ();
  start !file_ref ~config

(* clang logs/20260102-12:50:40/bench/zipwithSEC.c -D EAGER libC/*.c benchC/bench_json.c logs/20260102-12:50:40/SEC/zipwith*.c -o result/stdin.out -lgc -lcjson -O2 *)