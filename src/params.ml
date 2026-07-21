(*
 * params.ml --- parameters
 *
 * Copyright (C) 2008-2010  INRIA and Microsoft Corporation
 *)
open Ext
open Printf


let self_sum = Digest.file Sys.executable_name

(* must be a function because it must not be computed before all the
   modules are loaded. *)
let rawversion () =
  match Build_info.V1.version () with
   | None -> "development"
   | Some v -> Build_info.V1.Version.to_string v


let debug_flags : (string, unit) Hashtbl.t = Hashtbl.create 3
let add_debug_flag flg = Hashtbl.add debug_flags flg ()
let rm_debug_flag flg = Hashtbl.remove debug_flags flg
let debugging flg = Hashtbl.mem debug_flags flg

let nprocs = Sysconf.nprocs ()

let timeout_stretch = ref 1.0

let tb_sl = ref 0 (* toolbox start line *)
let tb_el = ref max_int (* toolbox end line *)
let input_files = ref []  (* List of input file names *)

let toolbox = ref false     (* Run in toolbox mode. *)
let toolbox_vsn = ref 1     (* Toolbox protocol version. *)

let no_fp = ref false
(* Don't use the fingerprints but still save them with the old ones. *)

let nofp_sl = ref 0
let nofp_el = ref 0
(* Don't use the fingerprints for obligations located
   between [nofp_sl] and [nofp_el] *)

let cleanfp = ref false (* Erase the fingerprint file. *)

let safefp = ref false
(* Check pm, zenon and isabelle versions before using fingerprints. *)

let wait = ref 3
(* Wait time before sending a "being proved" message to the toolbox. *)

let use_stdin = ref false
(* Read the document from stdin, if only one file is provided as an input. *)

let prefer_stdlib = ref false
(* If set to true, the TLAPM will prefer the modules from the STDLIB
   instead of modules with the same names in the search path. *)

type parser = | Tlapm | Sany

let parser_backend =
  ref
    (match Sys.getenv_opt "TLAPM_PARSER_BACKEND" with
     | None -> Tlapm
     | Some parser_str -> (
         match String.lowercase_ascii parser_str with
         | "sany" -> Sany
         | "tlapm" -> Tlapm
         | _ -> failwith ("TLAPM_PARSER_BACKEND: " ^ parser_str)))

let module_jar_paths = ref []

let noproving = ref false (* Don't send any obligation to the back-ends. *)

let printallobs = ref false
(* print unnormalized and normalized versions of obligations in toolbox mode *)


(* The backends directory should be resolved via the dune sites mechanism.
   If the sites are not available, then we assume this file layout to locate
   the Isabelle installation.
    - bin/tlapm
    - lib/tlapm/backends/Isabelle-install
  *)
let isabelle_base_path =
  let rec find paths =
    match paths with
    | [] ->
      let bin_dir = Filename.dirname Sys.executable_name in
      let prefix = Filename.dirname bin_dir in
      List.fold_left
        Filename.concat
        prefix
        ["lib"; "tlapm"; "backends"; "Isabelle-install"]
    | path :: other ->
      let isabelle_base = Filename.concat path "Isabelle-install" in
      match Sys.file_exists isabelle_base with
      | true -> isabelle_base
      | false -> find other
  in find Setup_paths.Sites.backends


type executable =
  | Unchecked of string * string * string (* exec, command, version_command *)
  | User of string                        (* command *)
  | Checked of string * string list       (* command, version *)
  | NotFound of string


type exec = executable ref


let path_prefix =
  sprintf "PATH='%s';" Paths.backend_path_string

(* Prefix that makes a prover process die together with tlapm.

   On Linux we run the prover through util-linux `setpriv --pdeathsig KILL`,
   which arms the kernel's parent-death signal (PR_SET_PDEATHSIG): the kernel
   sends SIGKILL to the prover as soon as its parent (tlapm) dies, including
   when tlapm is itself SIGKILLed or OOM-killed and can no longer run any
   cleanup. The leading `exec` is essential: it makes the prover *replace* the
   shell that launches it, so the prover becomes tlapm's direct child (the one
   the parent-death signal watches) instead of a grandchild under an
   intermediate `/bin/sh` that would keep the prover alive. This also leaves no
   stray shell behind.

   On platforms without this mechanism (macOS, Cygwin, or Linux without a
   recent enough `setpriv`) the prefix is empty and behaviour is unchanged. *)
let pdeathsig_prefix = lazy (
  let is_linux = Sys.os_type = "Unix" && Sys.file_exists "/proc/version" in
  (* Functional probe: run the no-op `true` under setpriv with the option we
     rely on. This checks in one shot that setpriv exists *and* actually
     supports --pdeathsig (util-linux >= 2.28); an older setpriv that has the
     binary but not the option would otherwise make every prover launch fail.
     A missing binary (127) or an unsupported option (non-zero) both fall back
     to the unchanged behaviour. *)
  let setpriv_ok () =
    Sys.command "setpriv --pdeathsig KILL true >/dev/null 2>&1" = 0 in
  if is_linux && setpriv_ok ()
  then "exec setpriv --pdeathsig KILL "
  else "")

let get_exec err e =
  match !e with
  | Unchecked (exec, cmd, vers) ->
    (*
    let tod = Unix.gettimeofday () |> int_of_float in
    let r = 10000 + (Random.int 10000) in
     let stat = sprintf "echo path prefix: \"%s\" ; %s stat `which %s` >/tmp/stat-%d-%d.txt"
                path_prefix path_prefix exec tod r in

     ignore (Sys.command stat);
     let check = sprintf "%s type %s >/tmp/check-%d-%d.txt" path_prefix exec tod r in
       *)
     let check = sprintf "%s type %s >/dev/null" path_prefix (Filename.quote exec) in
     (* eprintf "probing command: %s\n" check; *)
     begin match Sys.command check with
     | 0 ->
        let p = Unix.open_process_in (path_prefix ^ vers) in
        let v = Std.input_list p in
        let c = sprintf "%s %s%s" path_prefix (Lazy.force pdeathsig_prefix) cmd in
        e := Checked (c, v);
        c
     | _ ->
        let msg1 = sprintf "Executable %S not found" exec in
        let msg2 =
          if Filename.is_relative exec
          then sprintf " in this PATH:\n%s\n" Paths.backend_path_string
          else "."
        in
        let msg = msg1 ^ msg2 in
        Format.fprintf err "%s" msg;
        e := NotFound msg;
        failwith msg;
     end;
  | User (cmd) ->
     e := Checked (cmd, []);
     cmd
  | Checked (cmd, vers) -> cmd
  | NotFound msg -> failwith msg


let get_version e =
  match !e with
  | Checked (cmd, vers) -> vers
  | _ -> []


let make_exec cmd args version = ref (Unchecked (cmd, args, version))

let isabelle_success_string = "((TLAPS SUCCESS))"

(* ML string literal for arbitrary bytes, as Poly/ML accepts only printable
   ASCII in string literals. A port of Isabelle's ML_Syntax.print_string_bytes
   (src/Pure/ML/ml_syntax.scala). *)
let ml_string_bytes s =
  let print_byte c =
    match c with
    | '"' -> "\\\""
    | '\\' -> "\\\\"
    | '\t' -> "\\t"
    | '\n' -> "\\n"
    | '\012' -> "\\f"
    | '\r' -> "\\r"
    | c when Char.code c < 32 -> sprintf "\\^%c" (Char.chr (Char.code c + 64))
    | c when Char.code c < 127 -> String.make 1 c
    | c -> sprintf "\\%d" (Char.code c)
  in
  "\"" ^ String.fold_right (fun c acc -> print_byte c ^ acc) s "" ^ "\""

(* tlapm talks to Isabelle by loading a prebuilt heap directly into Poly/ML
   and evaluating ML, rather than going through the "isabelle process"
   wrapper which would need the JVM/Scala/rest of the Isabelle distribution.
   `Options` is a small heap/layer on top of the TLA+ heap containing
   the system options that "isabelle process" would otherwise reload via the
   JVM on every invocation.
   Each child heap records the absolute path of its parent as it was at
   build time, so `loadState` on the top heap breaks once the installation
   is moved. `loadHierarchy` takes the whole chain explicitly instead
   (this is also what Isabelle itself does). *)
let isabelle =
  let path sub = List.fold_left Filename.concat isabelle_base_path sub in
  let poly = path ["poly"; "poly"] in
  let ml_home = path ["poly"] in
  let heaps =
    ["Pure"; "TLA+"; "Options"]
    |> List.map (fun h -> ml_string_bytes (path ["heaps"; h]))
    |> String.concat ", "
  in
  let identifier_file = path ["etc"; "ISABELLE_IDENTIFIER"] in
  let cmd =
    Printf.sprintf
      "export ISABELLE_HOME='%s'; \
       export ML_HOME='%s'; \
       '%s' --eval %s \
            --eval \"(use_thy $file_ml; writeln \\\"%s\\\")\" </dev/null"
      isabelle_base_path ml_home poly
      (Filename.quote (sprintf "PolyML.SaveState.loadHierarchy [%s]" heaps))
      isabelle_success_string
  in
  make_exec poly cmd (sprintf "cat '%s'" identifier_file)


let zenon =
  make_exec "zenon" "zenon -p0 -x tla -oisar -max-time 1d \"$file\"" "zenon -v"


let cvc4 =
  if Sys.os_type = "Cygwin" then
    make_exec "cvc4" "cvc4 --lang=smt2 \"$winfile\"" "cvc4 --version"
  else
    make_exec "cvc4" "cvc4 --lang=smt2 \"$file\"" "cvc4 --version"


let yices = make_exec "yices" "yices -tc \"$file\"" "yices --version"

let z3 =
  if Sys.os_type = "Cygwin" then
    make_exec "z3"
              (* "z3 /smt2 /v:0 AUTO_CONFIG=false PULL_NESTED_QUANTIFIERS=true MBQI=true CNF_MODE=1 PI_BLOCK_LOOOP_PATTERNS=false `cygpath -w \"$file\"`" *)  (** MBQI_MAX_ITERATIONS=10 *)
              "z3 -smt2 -v:0 AUTO_CONFIG=false smt.MBQI=true \"$winfile\""
              "z3 -version"
  else
    make_exec "z3"
              (* "z3 -smt2 -v:0 AUTO_CONFIG=false PULL_NESTED_QUANTIFIERS=true MBQI=true CNF_MODE=1 \"$file\"" *)
              "z3 -smt2 -v:0 AUTO_CONFIG=false smt.MBQI=true \"$file\""
              "z3 -version"

let verit =
  make_exec "veriT"
            "veriT --input=smtlib2 --disable-ackermann \
                   --disable-banner --disable-print-success \"$file\""
            "echo unknown"

let zipper =
  make_exec "zipperposition"
            "zipperposition \"$file\""
            "zipperposition --version"


let spass_dfg =
  make_exec "SPASS"
            "SPASS -Auto -PGiven=0 -PProblem=0 -PStatistic=0 \"$file\""
            "echo unknown"
let spass_tptp =
  make_exec "SPASS"
            "SPASS -Auto -TPTP -PGiven=0 -PProblem=0 -PStatistic=0 \"$file\""
            "echo unknown"


let eprover =
  make_exec "eprover"
            "eprover --auto --tstp-format --silent \"$file\""
            "eprover --version"


let ls4 =
  make_exec "ls4"
            "ptl_to_trp -i $file | ls4"
            "echo unknown"


let smt_logic = ref "UFNIA"

(* The default SMT solver is now Z3. The user can override it with:
   - environment variable TLAPM_SMT_SOLVER
   - command-line option --solver
   - explicit directive in the BY statement
*)
let smt =
  try ref (User (Sys.getenv "TLAPM_SMT_SOLVER"))
  with Not_found -> ref !z3
    (* "verit --input=smtlib2 --disable-ackermann --disable-banner $file" *)
    (* "z3 /smt2 MODEL=true PULL_NESTED_QUANTIFIERS=true $file" *)
    (* Yices does not handle SMTLIB version 2 yet *)

let set_smt_solver slv = smt := User slv

let set_smt_logic logic = smt_logic := logic


let max_threads = ref nprocs

let stdlib_search_paths = Paths.stdlib_paths

(** Finds the actual path containing the STDLIB modules.
    The relative paths (-I +some) are based on this. *)
let stdlib_path : string option =
  Paths.find_path_containing Paths.stdlib_paths "TLAPS.tla"

(** The actual list of paths at which the library TLA files are searched. *)
let rev_search_path = ref (match stdlib_path with None -> [] | Some p -> [p])

(* Additional paths are added to the search list by keeping the base path as the first one. *)
let add_search_dir dir =
  let add dir =
    let rsp = !rev_search_path in
    let hd, tl = match stdlib_path with None -> ([], rsp) | Some p -> ([p], List.tl rsp) in
    if List.for_all (fun lp -> lp <> dir) rsp then
      rev_search_path :=  List.concat([hd; [dir]; tl])
  in
  let dir =
    if dir.[0] = '+' then
    match stdlib_path with
    | None -> failwith "base stdlib path unknown";
    | Some p -> Filename.concat p (String.sub dir 1 (String.length dir - 1))
    else dir
  in add dir

(* Reset the search path to the specified list. *)
let set_search_path dirs =
  let p = match stdlib_path with
  | None -> dirs
  | Some p -> p :: dirs
  in rev_search_path := p

let output_dir = ref "."

let default_method =
  ref [
    Method.Smt3 (Method.default_smt2_timeout, None);
    Method.Zenon Method.default_zenon_timeout;
    Method.Isabelle (Method.default_isabelle_timeout,
                     Method.default_isabelle_tactic);
  ]


let mk_meth name timeout =
  match name with
  | "zenon" ->
     let timeout = Option.default Method.default_zenon_timeout timeout in
     Method.Zenon timeout
  | "auto" | "blast" | "force" ->
     let timeout = Option.default Method.default_isabelle_timeout timeout in
     Method.Isabelle (timeout, name)
  | "smt" ->
     let timeout = Option.default Method.default_smt2_timeout timeout in
     Method.Smt3 (timeout, None)
  | "z3" ->
     let timeout = Option.default Method.default_smt2_timeout timeout in
     Method.Z33 (timeout, None)
  | "cvc4" ->
     let timeout = Option.default Method.default_smt2_timeout timeout in
     Method.Cvc33 timeout
  | "yices" ->
     let timeout = Option.default Method.default_smt2_timeout timeout in
     Method.Yices3 timeout
  | "verit" ->
     let timeout = Option.default Method.default_smt2_timeout timeout in
     Method.Verit timeout
  | "zipper" ->
     let timeout = Option.default Method.default_zipper_timeout timeout in
     Method.Zipper timeout
  | "spass" ->
     let timeout = Option.default Method.default_spass_timeout timeout in
     Method.Spass timeout
  | "tptp" ->
     let timeout = Option.default Method.default_tptp_timeout timeout in
     Method.Tptp timeout
  | "ls4" ->
     let timeout = Option.default Method.default_ls4_timeout timeout in
     Method.LS4 timeout
  | "fail" -> Method.Fail
  | _ -> failwith (sprintf "unknown method %S" name)


(** Raise Failure in case of syntax error or unknown method. *)
let parse_default_methods s =
  if s = "help" then begin
    printf "configured methods:\n\n" ;
    printf "  zenon   -- Zenon\n";
    printf "  auto    -- Isabelle with \"auto\" tactic\n";
    printf "  blast   -- Isabelle with \"blast\" tactic\n";
    printf "  force   -- Isabelle with \"force\" tactic\n";
    printf "  smt     -- Default SMT solver\n";
    printf "  z3      -- Z3\n";
    printf "  cvc4    -- CVC4\n";
    printf "  yices   -- Yices\n";
    printf "  verit   -- VeriT\n";
    printf "  spass   -- SPASS\n";
    printf "  zipper  -- Zipperposition\n";
    printf "  ls4     -- LS4\n";
    printf "\n" ;
    printf "  fail    -- Dummy method that always fails\n" ;
    exit 0
  end else begin
    let f x =
      if String.contains x ':' then
        try
          Scanf.sscanf x "%[^:]:%f" (fun name time -> mk_meth name (Some time))
        with Scanf.Scan_failure _ ->
          failwith "bad timeout specification: not a number"
      else
        mk_meth x None
    in
    List.map f (Ext.split s ',')
  end


let set_default_method meths =
  default_method := parse_default_methods meths


let verbose = ref false

let ob_flatten = ref true
let () =
  try match Sys.getenv "TLAPM_FLATTEN" with
    | "yes" | "true" -> ob_flatten := true
    | _ -> ob_flatten := false
  with Not_found -> ()

let pr_normal = ref true
let () =
  try match Sys.getenv "TLAPM_NORMALIZE" with
    | "yes" | "true" -> pr_normal := true
    | _ -> pr_normal := false
  with Not_found -> ()

let notl     = ref false
let xtla     = ref false
let use_xtla = ref false
let () =
  try match Sys.getenv "TLAPM_CACHE" with
    | "gen" ->
        xtla := true ;
        use_xtla := false
    | "use" ->
         xtla := true ;
        use_xtla:= true
    | _ ->
        xtla := false ;
        use_xtla := false
  with Not_found -> ()

(* The `cachedir` is where `tlapm`
stores fingerprint and auxiliary
files. This directory can be defined:
- via the environment variable
  that is read below, or
- via the command-line option
  `--cache-dir`
*)
let cachedir = ref ""
let () =
    try
        cachedir := Sys.getenv "TLAPM_CACHE_DIR";
    with Not_found ->
        cachedir := ".tlacache"
let set_tlapm_cache_dir dir = cachedir := dir


let keep_going   = ref false
let suppress_all = ref false
let check        = ref false
let summary      = ref false
let stats        = ref false

(* `--strict`: treat conditions that otherwise look like a successful run as
   errors (incomplete proofs, an explicit target that selects no obligation,
   failed obligations) and exit with a non-zero, condition-specific code. *)
let strict       = ref false

(* Accumulated process exit status used under `--strict`. 0 means a clean,
   complete verification. Several conditions may co-occur in a single run; the
   exit code reflects the most severe one. Severity ordering (most severe
   first):
     3   internal error           (emitted by the top-level exception handler)
     10  proof obligation failed  (proof-wrong)
     11  incomplete proof         (missing/omitted steps; proof-gappy)
     12  empty proof target       (explicit target selected no obligation)
   The numeric values are stable identifiers; severity is defined by
   [strict_severity], not by numeric magnitude (3 is the most severe but the
   smallest non-zero code, kept for backwards compatibility). *)
let exit_status  = ref 0

let strict_severity = function
  | 0  -> 0
  | 12 -> 1
  | 11 -> 2
  | 10 -> 3
  | 3  -> 4
  | _  -> 5

(* Raise [exit_status] to [code] if [code] is more severe than what was already
   recorded. *)
let note_strict_failure code =
  if strict_severity code > strict_severity !exit_status then
    exit_status := code

(* True when the user restricted the run to an explicit proof target, e.g. via
   `--line` or a `--toolbox` range. A whole-module run keeps the defaults
   [tb_sl = 0] and [tb_el = max_int]. *)
let has_explicit_target () =
  !tb_sl > 0 || !tb_el < max_int

let solve_cmd cmd file =
  let vars =
    sprintf "file=%s; file_ml=%s;"
      (Filename.quote file) (Filename.quote (ml_string_bytes file))
  in
  if Sys.os_type = "Cygwin" then
    sprintf "%s winfile=\"`cygpath -a -w \"$file\"`\"; %s" vars (get_exec Format.err_formatter cmd)
  else
    sprintf "%s %s" vars (get_exec Format.err_formatter cmd)


let external_tool_config (err : Format.formatter) force (name, tool) =
  if force then begin
    try ignore (get_exec err tool) with Failure _ -> ()
  end;
  match !tool with
  | Checked (cmd, []) ->
      [sprintf "%s == %S" name cmd]
  | Checked (cmd, v::_) ->
      [sprintf "%s == %S" name cmd;
       sprintf "%s version == %S" name v]
  | NotFound msg ->
      [msg]
  | _ -> []


let configuration err toolbox force =
  let library_path = (match stdlib_path with
  | Some path -> "\"" ^ (String.escaped path) ^ "\"";
  | None -> "N/A")
  in
  let lines =
    [ "version == \"" ^ rawversion () ^ "\""
    ; "built_with == \"OCaml " ^ Sys.ocaml_version ^ "\""
    ; "tlapm_executable == \"" ^ Sys.executable_name ^ "\""
    ; "max_threads == " ^ string_of_int !max_threads
    ; "library_path == " ^  library_path ]
    @ begin match !rev_search_path with
      | [] -> ["search_path == << >>"]
      | [p] -> ["search_path == << \"" ^ p ^ "\" >>"]
      | last :: sp -> begin
          let sp = List.rev sp in
          let first_line = "search_path == << \"" ^ List.hd sp ^ "\"" in
          let mid_lines = List.map begin
            fun l -> "                , \"" ^ l ^ "\""
          end (List.tl sp) in
          let last_line = "                , \"" ^ last ^ "\" >>" in
          first_line :: mid_lines @ [last_line]
        end
      end
    @ List.flatten (List.map (external_tool_config err force)
                             [("Isabelle", isabelle);
                              ("zenon", zenon);
                              ("CVC4", cvc4);
                              ("Yices", yices);
                              ("Z3", z3);
                              ("VeriT", verit);
                              ("SMT", smt);
                              ("Spass", spass_tptp);
                              ("Zipperposition", zipper);
                              ("LS4", ls4);
                             ])
    @ [ "flatten_obligations == " ^ (if !ob_flatten then "TRUE" else "FALSE")
      ; "normalize == " ^ (if !pr_normal then "TRUE" else "FALSE") ]
  in
  let (header, footer) =
    if toolbox then ([], []) else
      let h = "-------------------- tlapm configuration --------------------" in
      ([h], [String.make (String.length h) '='])
  in
  header @ lines @ footer


let printconfig err force =
  String.concat "\n" (configuration err false force)

let print_config_toolbox force =
  String.concat "\n" (configuration Format.err_formatter true force)


let zenon_version = ref None

let check_zenon_ver () =
  let zen = get_exec Format.err_formatter zenon in
  match get_version zenon with
  | [] -> ()
  | ret :: _ ->
     Scanf.sscanf ret
       "zenon version %d.%d.%d [%c%d] %4d-%02d-%02d"
       (fun _ _ _ _ znum year month date ->
          zenon_version := Some (zen, znum, year * 10000 + month * 100 + date))


let get_zenon_verfp () = if !zenon_version = None then check_zenon_ver ();
  "Zenon version ["^(string_of_int (let _,znum,_ = Option.get !zenon_version in znum))^"]"

let isabelle_version = ref None

let check_isabelle_ver () =
  (try ignore (get_exec Format.err_formatter isabelle) with Failure _ -> ());
  match get_version isabelle with
  | [] -> ()
  | ret :: _ ->
     isabelle_version := Some (List.hd (Ext.split ret ':'))

let get_isabelle_version () =
  if !isabelle_version = None then check_isabelle_ver ();
  match !isabelle_version with
  | None -> "(unknown)"
  | Some s -> s


let fpf_out: string option ref = ref None

let fpf_in: string option ref = ref None

let fp_loaded = ref false

let fp_original_number = ref (-1)

let fp_hist_dir = ref ""

let fp_deb = ref false

let backend_timeout = ref 5.
(** How much time a back-end is allowed to spend processing the obligation
   before sending it to its external prover. This gets multiplied by
   timeout_stretch before use.
*)
