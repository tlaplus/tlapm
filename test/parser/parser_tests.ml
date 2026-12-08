(** This file runs a battery of TLA+ syntax fragments against TLAPM's syntax
    parser. It then takes the resulting parse tree and translates it into a
    normalized S-expression form to compare with the associated expected AST.
    Tests are sourced from the standardized syntax test corpus at:
    https://github.com/tlaplus/rfcs/tree/2a772d9dd11acec5d7dedf30abfab91a49de48b8/language_standard/tests/tlaplus_syntax
*)

open Tlapm_lib;;

open Syntax_corpus_file_parser;;

module Errors = Tlapm_lib__Errors

let last_parse_error = ref "<none>"

(** Calls TLAPM's parser with the given input. Catches all exceptions and
    treats them as parse failures.
    @param input The TLA+ fragment to parse.
    @return None if parse failure, syntax tree root if successful.
*)
let parse (input : string) : Module.T.mule option =
  try module_of_string input
  with e ->
    last_parse_error := Printexc.to_string e;
    None

(** Names of tests that are known to fail due to TLAPM parser bugs.
    @param test Information about the test.
    @return Whether the test is expected to fail.
*)
let expect_parse_failure (test : syntax_test) : bool =
  List.mem test.info.name @@
  match !Tlapm_lib__Params.parser_backend with
  | Tlapm -> [

    (* https://github.com/tlaplus/tlapm/issues/54#issuecomment-2435515180 *)
    "RECURSIVE inside LET/IN";
    "Conjlist with RECURSIVE in LET/IN";
    "Disjlist with RECURSIVE in LET/IN";

    (* https://github.com/tlaplus/tlapm/issues/161 *)
    "Infix Minus as Parameter";
    "Prefix Operator References";

    (* https://github.com/tlaplus/tlapm/issues/162 *)
    "Cartesian Product Infix Op Definition";
    "Cartesian Product Declaration as Parameter";

    (* https://github.com/tlaplus/tlapm/issues/163 *)
    "Bitfield Number Formats";

    (* https://github.com/tlaplus/tlapm/issues/165 *)
    "Proof by QED with implicit step level";

    (* https://github.com/tlaplus/tlapm/issues/166 *)
    "Use & Hide Modules";
    "Proof by Module References";

    (* https://github.com/tlaplus/tlapm/issues/167 *)
    "Proof with INSTANCE step type";

    (* https://github.com/tlaplus/tlapm/issues/168 *)
    "Invalid parentheses use in jlist";

    (* https://github.com/tlaplus/tlapm/issues/169 *)
    "Label interfering with precedence";
    
    (* https://github.com/tlaplus/tlapm/issues/156 *)
    "Step Expression With Parameterized Subscript";

    (* https://github.com/tlaplus/tlapm/issues/170 *)
    "Implicit Proof Steps With Names";
    "Plus Proof Step With Name";

    (* https://github.com/tlaplus/tlapm/issues/172 *)
    "Invalid LOCAL Declaration of THEOREM";
    "Invalid LOCAL Declaration of ASSUME";
    "Invalid LOCAL Declaration of USE";
    
    (* https://github.com/tlaplus/tlapm/issues/173 *)
    "Decimal No Leading Zero (GH tlaplus/tlaplus #596)";

    (* https://github.com/tlaplus/tlapm/issues/173 *)
    "Nonfix Submodule Excl (GH tlaplus/tlaplus #GH884)";
    "Nonfix Double Exclamation Operator (GH TSTLA #GH97, GH tlaplus/tlaplus #884)";
  ]
  | Sany -> [
    "Label with Subexpression Prefix (GH tlaplus/tlaplus #885)";
    "Empty Tuple Quantification (GH tlaplus/tlaplus #888)";

    (* https://github.com/tlaplus/tlaplus/issues/616 *)
    "Invalid Use of LOCAL in LET/IN";
    "Invalid Use of LOCAL in Proof";

    (* https://github.com/tlaplus/tlaplus/issues/737 *)
    "Step Expression Requiring Lookahead";

    (* https://github.com/tlaplus/tlaplus/issues/884 *)
    "Nonfix Minus (GH tlaplus/tlaplus #GH884)";
    "Nonfix Submodule Excl (GH tlaplus/tlaplus #GH884)";
    "Nonfix Double Exclamation Operator (GH TSTLA #GH97, GH tlaplus/tlaplus #884)";

    (* https://github.com/tlaplus/tlaplus/issues/893 *)
    "Negative Prefix Op on RHS of Infix (GH tlaplus/tlaplus #893)";

    (* https://github.com/tlaplus/tlaplus/issues/1021 *)
    "Mistaken Set Filter Tuples Test";

    (* https://github.com/tlaplus/tlaplus/issues/1418 *)
    "Mixed Recursive Declarations";

    (* MODULE facts in USE/HIDE are exported as ModuleNodeRef, which TLAPM
       cannot convert into an expression *)
    "Use & Hide Modules";

    (* Syntactically valid, but SANY also checks levels and rejects them
       with a level error *)
    "Precedence / parentheses disambiguate: ([] A) = B";
    "Precedence / parentheses disambiguate: (UNCHANGED A)'";
    "Precedence / parentheses disambiguate: UNCHANGED (A')";
    "Precedence / parentheses disambiguate: ([] A)'";
    "Precedence / parentheses disambiguate: [] (A')";
    "Precedence / parentheses disambiguate: (<> A)'";
    "Precedence / parentheses disambiguate: <> (A')";
    "Precedence / unambiguous expressions: A''";
    "Precedence / postfix chains: A''";

    (* Syntactically valid, but SANY's semantic analysis rejects them:
       unknown operator, nonexistent operand, <*> or <+> used for a named
       step, missing module, modules neither extended nor instantiated *)
    "Subexpression Tree Navigation";
    "Proof Step ID Subexpression Tree Navigation";
    "Implicit Proof Steps With Names";
    "Plus Proof Step With Name";
    "Proof with INSTANCE step type";
    "Proof by Module References";
  ]

(** Names of tests that are unable to match the expected output tree, but not
    because of a bug; instead, the TLAPM syntax tree doesn't contain the
    (usually extraneous) necessary information to fully populate the output
    tree with the expected children.
    @param test Information about the test.
    @return Whether the test should skip the tree comparison phase.
*)
let should_skip_tree_comparison (test : syntax_test) : bool =
  List.mem test.info.name @@
  match !Tlapm_lib__Params.parser_backend with
  | Tlapm -> [
    (* In TLAPM's ASSUME/PROVE parsing, NEW identifiers with unspecified 
       level are by default Constant instead of Unknown *)
    "Assume/Prove With New Identifier of Unspecified Level";
    
    (* Jlist terminated by single line comment omitted in TLAPM AST *)
    "Keyword-Unit-Terminated Conjlist";
    "Keyword-Unit-Terminated Disjlist";

    (* Unnecessary parentheses omitted in TLAPM AST *)
    "Nested Parentheses";

    (* TLAPM AST does not distinguish between nonfix and infix ops *)
    "Lexically-Conflicting Nonfix Operators";
    "Minus and Negative";
    "Nonfix Minus (GH tlaplus/tlaplus #GH884)";
    "Nonfix Prefix Operators";
    "Nonfix Infix Operators";
    "Nonfix Postfix Operators";

    (* TLAPM uses function literals for function definitions *)
    (* See: https://github.com/tlaplus/tlapm/issues/237 *)
    "Function Literal";

    (* TLAPM makes multi-parameter EXCEPT update statements into tuples *)
    "Record Update with Multiple Parameters";
    "Record Update with Tuple and Non-Tuple Parameters";
    
    (* TLAPM does not distinguish between <=> and \equiv *)
    "IFF Disambiguation"
  ]
  | Sany -> []

(** Names of tests that are expected to fail the tree comparison phase due to
    bugs in TLAPM's syntax parser.
    @param test Information about the test.
    @return Whether the test is expected to fail the tree comparison phase.
*)
let expect_tree_comparison_failure (test : syntax_test) : bool =
  List.mem test.info.name @@
  match !Tlapm_lib__Params.parser_backend with
  | Tlapm -> [
    (* TLAPM appears to simply return an empty set here? *)
    (* https://github.com/tlaplus/tlapm/issues/235 *)
    "Mistaken Set Filter Tuples Test";
  ]
  | Sany -> []

(** Module declaring the identifiers and user-definable operators used by the
    accept, equiv and error-with-diagnostic tests, which are not otherwise
    declared. TLAPM's parser does not need them, but SANY also performs
    semantic analysis and rejects undeclared names.
*)
let sany_prelude = {|
---- MODULE SanyTestPrelude ----
EXTENDS Integers
CONSTANTS A, B, C, D
a $ b == 0
a $$ b == 0
a %% b == 0
a ++ b == 0
a / b == 0
a ^+ == 0
a ^* == 0
a \o b == 0
====
|}

(** With the SANY backend, make the module in the given input extend
    {!sany_prelude}, and append the latter. Leave the input untouched with the
    TLAPM backend, or if it has no line after its module header.
    @param input The TLA+ input of the test.
    @return The input to give to the parser.
*)
let with_sany_prelude (input : string) : string =
  match !Tlapm_lib__Params.parser_backend, String.index_opt input '\n' with
  | Tlapm, _ | Sany, None -> input
  | Sany, Some i ->
     let header = String.sub input 0 (i + 1) in
     let rest = String.sub input (i + 1) (String.length input - i - 1) in
     header ^ "EXTENDS SanyTestPrelude\n" ^ rest ^ "\n" ^ sany_prelude

(** With the SANY backend, rewrite the expected tree into the form that the
    SANY import produces, since SANY's semantic tree does not keep some
    syntactic details:
    - parentheses are omitted;
    - each declared name gets its own CONSTANT or VARIABLE declaration;
    - EXCEPT subscripts that are string literals become record fields
      ([!["a"]] is the same as [!.a]).
    Leave the tree untouched with the TLAPM backend.
    @param tree The expected tree of the test.
    @return The tree to compare with the parser output.
*)
let normalize_expected_tree (tree : Sexplib.Sexp.t) : Sexplib.Sexp.t =
  let open Sexplib.Sexp in
  let split_declaration = function
    | List (Atom ("constant_declaration" | "variable_declaration" as kind) :: names) ->
       List.map (fun name -> List [Atom kind; name]) names
    | node -> [node]
  in
  let rec normalize = function
    | List [Atom "parentheses"; node] -> normalize node
    | List [Atom "except_update_fn_appl"; List [Atom "string"]] ->
       List [Atom "except_update_record_field"; List [Atom "identifier_ref"]]
    | List nodes -> List (List.concat_map split_declaration (List.map normalize nodes))
    | Atom _ as atom -> atom
  in
  match !Tlapm_lib__Params.parser_backend with
  | Tlapm -> tree
  | Sany -> normalize tree

open OUnit2;;

(** Check that printing produces parseable text, preserves expression structure
    and label scope, and produces the same text when printed again.

    1. Parse the input module and extract its expression.
    2. Print the expression and reparse the text in a fresh module.
    3. For comparison only, encode labels as ordinary calls: L::A becomes
       <label:L>(A). Eq.expr otherwise discards labels and misses scope changes.
    4. Compare the original and reparsed expressions using Eq.expr, which
       ignores source annotations and syntactic parentheses.
    5. Print the reparsed expression and check that the text matches step 2. *)
let check_roundtrip input =
  let open Property in
  let open Expr.T in
  let expression input =
    match module_of_string input with
    | Some {core = {Module.T.body = [u]; _}; _} -> (
        match u.core with
        | Module.T.Definition ({core = Operator (_, e); _}, _, _, _) -> e
        | _ -> assert_failure "Expected an operator definition")
    | _ -> assert_failure ("Could not parse round-trip input: " ^ input)
  in
  (* Make labels visible to Eq.expr, which otherwise ignores all Parens. *)
  let labels = object (self)
    inherit [unit] Expr.Visit.map as super
    method! expr scx e = match e.core with
      | Parens (body, {core = Nlabel (name, params); _}) ->
          let params = List.map (fun h -> noprops (String h.core)) params in
          noprops (Apply (noprops (Opaque ("<label:" ^ name ^ ">")),
            params @ [self#expr scx body]))
      | _ -> super#expr scx e
  end in
  let comparable = labels#expr ((), Util.Deque.empty) in
  let print = Format.asprintf "%a"
    (Expr.Fmt.pp_print_expr (Util.Deque.empty, Ctx.with_try_print_src Ctx.dot)) in
  let original = expression input in
  let printed = print original in
  let reparsed = expression
    (Printf.sprintf "---- MODULE Roundtrip ----\nResult == %s\n====\n" printed) in
  assert_bool ("Printing changed the expression: " ^ printed)
    (Expr.Eq.expr (comparable original) (comparable reparsed));
  assert_equal ~printer:Fun.id printed (print reparsed)

let run_test test _ =
  skip_if test.skip "Test has skip attribute";
  match test.test with
  | Roundtrip_test input ->
    skip_if (!Tlapm_lib__Params.parser_backend = Sany)
      "Round-trip tests check TLAPM's printer, not the parser";
    check_roundtrip input
  | Accept_test input -> (
    let b = expect_parse_failure test in
    match parse (with_sany_prelude input) with
    | None ->
       let msg = Printf.sprintf "Expected parse success, got: %S" !last_parse_error in
       assert_bool msg b
    | Some _ -> assert_bool "Expected accept test to fail" (not b)
  )
  | Equiv_test input -> (
    let open Property in
    let b = expect_parse_failure test in
    match parse (with_sany_prelude input) with
    | None ->
       let msg = Printf.sprintf "Expected parse success, got: %S" !last_parse_error in
       assert_bool msg b
    | Some _ when b -> assert_failure "Expected equiv test to fail"
    | Some {core = {Module.T.body = [actual; reference]; _}; _} ->
      let body name u = match u.core with
        | Module.T.Definition ({core = Expr.T.Operator (n, e); _}, _, _, _)
            when n.core = name -> e
        | _ -> assert_failure ("Expected definition " ^ name)
      in
      assert_bool "Actual and Reference have different ASTs"
        (Expr.Eq.expr (body "Actual" actual) (body "Reference" reference))
    | _ -> assert_failure "Expected a module with Actual and Reference definitions"
  )
  | Error_test (input, Some expected) -> (
    Errors.reset ();
    let input = with_sany_prelude input in
    match !Tlapm_lib__Params.parser_backend with
    | Sany ->
      (* The expected diagnostic is TLAPM's; only check that SANY fails. *)
      assert_bool "Expected parse failure" (Option.is_none (parse input))
    | Tlapm ->
      assert_bool "Expected parse failure" (Option.is_none (module_of_string input));
      let actual = Option.value ~default:"" !Errors.msg in
      let matches =
        try ignore (Str.search_forward (Str.regexp_string expected) actual 0); true
        with Not_found -> false
      in
      assert_bool (Printf.sprintf "Expected diagnostic containing %S, got %S" expected actual) matches
  )
  | Error_test (input, None) -> (
    let b = expect_parse_failure test in
    match parse input with
    | None -> assert_bool "Expected error test to fail" (not b)
    | Some _ -> assert_bool "Expected parse failure" b
  )
  | Expected_test (input, expected) -> (
      match parse input with
      | None ->
         let b = expect_parse_failure test in
         let msg = Printf.sprintf "Expected parse success, got: %S" !last_parse_error in
         assert_bool msg b
      | Some tlapm_output ->
        skip_if (should_skip_tree_comparison test) "Skipping parse tree comparison";
        let open Tlapm_lib__Sany in
        let open Sexplib in
        let actual = module_to_sexp tlapm_output in
        let expected = normalize_expected_tree expected in
        let b = expect_tree_comparison_failure test in
        if Sexp.equal expected actual
        then assert_bool "Expected parse test to fail" (not b)
        else
          let open Sexp_diff in
          let diff = Algo.diff ~original:expected ~updated:actual () in
          let options = Display.Display_options.(create Layout.Single_column) in
          let text = Display.display_with_ansi_colors options diff in
          assert_bool text b
  )

let rec ounit_of_shape (x : _ Shape.t) =
  ounit_of_shape_content x.label x.content

and ounit_of_shape_content label : _ Shape.content -> _ = function
  | Atom t -> label >:: run_test t
  | List xs -> label >::: List.map ounit_of_shape xs

(** Gathers all syntax test files, parses them, then runs the cases they
    contain as tests against TLAPM's syntax parser, skipping or expecting
    failure as appropriate.
*)
let tests =
  Shape.{
      label = "Standardized syntax test corpus";
      content = get_all_tests_under "syntax_corpus";
  }
  |> ounit_of_shape

(** The OUnit2 test entrypoint. *)
let () = run_test_tt_main tests
