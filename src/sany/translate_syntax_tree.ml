(** This file contains functionality for translating TLAPM's syntax tree
    format into the common TLA+ syntax corpus format, for comparison of
    expected with actual parse trees for a given parse input.
*)

open Sexplib;;
open Module.T;;
open Expr.T;;
open Proof.T;;
open Util;;

type field_or_node =
  | Field of string * ts_node
  | Node of ts_node
and ts_node = {
  name : string;
  children : field_or_node list;
}

let leaf_node (name : string) : ts_node = {
  name;
  children = []
}

let leaf (name : string) : field_or_node = Node (leaf_node name)

let field_leaf (field_name : string) (name : string) : field_or_node =
  Field (field_name, leaf_node name)

let node_list (ls : ts_node list) : field_or_node list =
  List.map (fun e -> Node e) ls

let node_list_map (f : 'a -> ts_node) (ls : 'a list) : field_or_node list =
  node_list (List.map f ls)

let field_list (field : string) (ls : 'a list) : field_or_node list =
  List.map (fun e -> Field (field, e)) ls

let field_list_map (field : string) (f : 'a -> ts_node) (ls : 'a list) : field_or_node list =
  field_list field (List.map f ls)

let rec ts_node_to_sexpr (node : ts_node) : Sexp.t =
  let flatten_child (child : field_or_node) : Sexp.t list =
    match child with
    | Field (name, node) -> [
        Atom (name ^ ":");
        ts_node_to_sexpr node
      ]
    | Node (node) -> [ts_node_to_sexpr node]
  in
  Sexp.(List
    (Atom node.name ::
      List.flatten (List.map flatten_child node.children)
    )
  )

let rec repeat (count : int) (elem : 't) : 't list =
  if count = 0 then [] else elem :: (repeat (count - 1) elem)

let rec take (count : int) (ls : 't list) : 't list =
  if count > (List.length ls)
  then failwith (Printf.sprintf "Attempted to take %d elements from list of length %d" count (List.length ls))
  else match count, ls with
  | 0, _ -> []
  | n, [] -> failwith (Printf.sprintf "Attempted to take %d elements from empty list" n)
  | n, x :: xs -> x :: (take (n - 1) xs)

let last (ls : 't list) : 't = List.nth ls ((List.length ls) - 1)

type operator =
  | Prefix of string
  | Infix of string
  | Postfix of string
  | ProofStepId
  | Named of string

type op_shape =
  | Declaration
  | Reference

(** The standardized test corpus requires counting escaped strings (for syntax
    highlighting reasons) so we do a foldl over the characters of the string
    determining whether each character was preceded by a backslash, counting
    up the number of escaped characters in the string.
*)
let translate_string (str : string) : ts_node = {
  name = "string";
  children =
    let (_, escape_count) = String.fold_left (
      fun (is_escaped, acc) c ->
        match is_escaped, c with
        | (true, 't') -> (false, acc + 1)
        | (true, 'n') -> (false, acc + 1)
        | (true, 'r') -> (false, acc + 1)
        | (true, 'f') -> (false, acc + 1)
        | (true, '*') -> (false, acc + 1)
        | (true, '"') -> (false, acc + 1)
        | (true, '\\') -> (false, acc + 1)
        | (_, '\\') -> (true, acc)
        | _ -> (false, acc)
      ) (false, 0) str in
    repeat escape_count (leaf "escape_char")
}

type proof_step_id_parse_state =
| Start
| LessThan
| Level
| Name

(** Manual parsing function so we don't need to import a regex library. *)
let is_proof_step_id (id : string) : bool =
  let is_number (c : char) : bool =
    let ord = Char.code c in
    48 <= ord && ord <= 57
  in let is_letter (c : char) : bool =
    let ord = Char.code c in
    65 <= ord && ord <= 90 || 97 <= ord && ord <= 122
  in let rec parse_proof_step_id (state : proof_step_id_parse_state) (idx : int) : bool =
    if idx < (String.length id)
    then let c = String.get id idx
    in match state with
    | Start ->
      if c = '<'
      then parse_proof_step_id LessThan (idx + 1)
      else false
    | LessThan ->
      if is_number c
      then parse_proof_step_id Level (idx + 1)
      else false
    | Level ->
      if is_number c
      then parse_proof_step_id Level (idx + 1)
      else if c = '>' then parse_proof_step_id Name (idx + 1) else false
    | Name ->
      if is_letter c
      then parse_proof_step_id Name (idx + 1)
      else false
    else match state with
    | Name -> true
    | _ -> false
  in parse_proof_step_id Start 0

let str_to_op (op_str : string) : operator =
  match op_str with
  | "~"         -> Prefix   "lnot"
  | "UNION"     -> Prefix   "union"
  | "SUBSET"    -> Prefix   "powerset"
  | "DOMAIN"    -> Prefix   "domain"
  | "-."        -> Prefix   "negative"
  | "ENABLED"   -> Prefix   "enabled"
  | "UNCHANGED" -> Prefix   "unchanged"
  | "[]"        -> Prefix   "always"
  | "<>"        -> Prefix   "eventually"

  | "=>"        -> Infix    "implies"
  | "-+->"      -> Infix    "plus_arrow"
  | "\\equiv"   -> Infix    "equiv"
  | "<=>"       -> Infix    "equiv"
  | "~>"        -> Infix    "leads_to"
  | "/\\"       -> Infix    "land"
  | "\\land"    -> Infix    "land"
  | "\\/"       -> Infix    "lor"
  | "\\lor"     -> Infix    "lor"
  | ":="        -> Infix    "assign"
  | "::="       -> Infix    "bnf_rule"
  | "="         -> Infix    "eq"
  | "/="        -> Infix    "neq"
  | "#"         -> Infix    "neq"
  | "<"         -> Infix    "lt"
  | ">"         -> Infix    "gt"
  | "<="        -> Infix    "leq"
  | "=<"        -> Infix    "leq"
  | "\\leq"     -> Infix    "leq"
  | ">="        -> Infix    "geq"
  | "\\geq"     -> Infix    "geq"
  | "\\approx"  -> Infix    "approx"
  | "|-"        -> Infix    "rs_ttile"
  | "|="        -> Infix    "rd_ttile"
  | "-|"        -> Infix    "ls_ttile"
  | "=|"        -> Infix    "ld_ttile"
  | "\\asymp"   -> Infix    "asymp"
  | "\\cong"    -> Infix    "cong"
  | "\\doteq"   -> Infix    "doteq"
  | "\\gg"      -> Infix    "gg"
  | "\\ll"      -> Infix    "ll"
  | "\\in"      -> Infix    "in"
  | "\\notin"   -> Infix    "notin"
  | "\\prec"    -> Infix    "prec"
  | "\\succ"    -> Infix    "succ"
  | "\\preceq"  -> Infix    "preceq"
  | "\\succeq"  -> Infix    "succeq"
  | "\\propto"  -> Infix    "propto"
  | "\\sim"     -> Infix    "sim"
  | "\\simeq"   -> Infix    "simeq"
  | "\\sqsubset"-> Infix    "sqsubset"
  | "\\sqsupset"-> Infix    "sqsupset"
  | "\\sqsubseteq"-> Infix  "sqsubseteq"
  | "\\sqsupseteq"-> Infix  "sqsupseteq"
  | "\\subset"  -> Infix    "subset"
  | "\\supset"  -> Infix    "supset"
  | "\\subseteq"-> Infix    "subseteq"
  | "\\supseteq"-> Infix    "supseteq"
  | "@@"        -> Infix    "compose"
  | ":>"        -> Infix    "map_to"
  | "<:"        -> Infix    "map_from"
  | "\\"        -> Infix    "setminus"
  | "\\cap"     -> Infix    "cap"
  | "\\intersect"-> Infix   "cap"
  | "\\cup"     -> Infix    "cup"
  | "\\union"   -> Infix    "cup"
  | ".."        -> Infix    "dots_2"
  | "..."       -> Infix    "dots_3"
  | "+"         -> Infix    "plus"
  | "++"        -> Infix    "plusplus"
  | "\\oplus"   -> Infix    "oplus"
  | "(+)"       -> Infix    "oplus"
  | "\\ominus"  -> Infix    "ominus"
  | "(-)"       -> Infix    "ominus"
  | "%"         -> Infix    "mod"
  | "%%"        -> Infix    "modmod"
  | "|"         -> Infix    "vert"
  | "||"        -> Infix    "vertvert"
  | "-"         -> Infix    "minus"
  | "--"        -> Infix    "minusminus"
  | "&"         -> Infix    "amp"
  | "&&"        -> Infix    "ampamp"
  | "\\odot"    -> Infix    "odot"
  | "(.)"       -> Infix    "odot"
  | "\\oslash"  -> Infix    "oslash"
  | "(/)"       -> Infix    "oslash"
  | "\\otimes"  -> Infix    "otimes"
  | "(\\X)"     -> Infix    "otimes"
  | "*"         -> Infix    "mul"
  | "**"        -> Infix    "mulmul"
  | "/"         -> Infix    "slash"
  | "//"        -> Infix    "slashslash"
  | "\\bigcirc" -> Infix    "bigcirc"
  | "\\bullet"  -> Infix    "bullet"
  | "\\div"     -> Infix    "div"
  | "\\o"       -> Infix    "circ"
  | "\\circ"    -> Infix    "circ"
  | "\\star"    -> Infix    "star"
  | "!!"        -> Infix    "excl"
  | "##"        -> Infix    "hashhash"
  | "$"         -> Infix    "dol"
  | "$$"        -> Infix    "doldol"
  | "??"        -> Infix    "qq"
  | "\\sqcap"   -> Infix    "sqcap"
  | "\\sqcup"   -> Infix    "sqcup"
  | "\\uplus"   -> Infix    "uplus"
  | "\\times"   -> Infix    "times"
  | "\\X"       -> Infix    "times"
  | "\\wr"      -> Infix    "wr"
  | "\\cdot"    -> Infix    "cdot"
  | "^"         -> Infix    "pow"
  | "^^"        -> Infix    "powpow"

  | "'"         -> Postfix  "prime"
  | "^+"        -> Postfix  "sup_plus"
  | "^#"        -> Postfix  "sup_hash"
  | "^*"        -> Postfix  "asterisk"

  | _           -> if is_proof_step_id op_str then ProofStepId else Named op_str

let translate_proof_step_id (shape : op_shape) : ts_node = {
  name = (match shape with
    | Reference -> "proof_step_ref"
    | Declaration -> "proof_step_id");
  children = [leaf "level"; leaf "name"]
}

let as_specific_name (shape : op_shape) (id : string) : ts_node =
  match id with
  | "Nat" -> leaf_node "nat_number_set"
  | "Int" -> leaf_node "int_number_set"
  | "Real" -> leaf_node "real_number_set"
  | "FALSE" -> leaf_node "boolean"
  | "TRUE" -> leaf_node "boolean"
  | "STRING" -> leaf_node "string_set"
  | "BOOLEAN" -> leaf_node "boolean_set"
  | _ -> leaf_node (
      match shape with
      | Declaration -> "identifier"
      | Reference -> "identifier_ref"
    )

let op_to_node (shape : op_shape) (op : operator) : ts_node =
  match op with
  | Prefix symbol -> {name = "prefix_op_symbol"; children = [leaf symbol]}
  | Infix symbol -> {name = "infix_op_symbol"; children = [leaf symbol]}
  | Postfix symbol -> {name = "postfix_op_symbol"; children = [leaf symbol]}
  | ProofStepId -> translate_proof_step_id shape
  | Named name -> as_specific_name shape name

let as_bound_op (op : Expr.T.expr) : operator =
  match op.core with
  | Opaque name -> Named name
  | _ -> Named "expr_as_bound_op_ph"

let builtin_to_op (builtin : Builtin.builtin) : operator =
  match builtin with
  | Nat       -> Named    "natural_number_set"
  | Int       -> Named    "int_number_set"
  | Real      -> Named    "real_number_set"
  | TRUE      -> Named    "TRUE"
  | FALSE     -> Named    "FALSE"
  | BOOLEAN   -> Named    "BOOLEAN"
  | STRING    -> Named    "STRING"
  | UNCHANGED -> Prefix   "unchanged"
  | ENABLED   -> Prefix   "enabled"
  | SUBSET    -> Prefix   "powerset"
  | UNION     -> Prefix   "union"
  | DOMAIN    -> Prefix   "domain"
  | Neg       -> Prefix   "lnot"
  | Box _     -> Prefix   "always"
  | Diamond   -> Prefix   "eventually"
  | Plus      -> Infix    "plus"
  | Minus     -> Infix    "minus"
  | Times     -> Infix    "mul"
  | Mem       -> Infix    "in"
  | Notmem    -> Infix    "notin"
  | Implies   -> Infix    "implies"
  | Equiv     -> Infix    "equiv"
  | Conj      -> Infix    "land"
  | Disj      -> Infix    "lor"
  | Eq        -> Infix    "eq"
  | Neq       -> Infix    "neq"
  | Setminus  -> Infix    "setminus"
  | Cap       -> Infix    "cap"
  | Cup       -> Infix    "cup"
  | Subseteq  -> Infix    "subseteq"
  | Leadsto   -> Infix    "leads_to"
  | Cdot      -> Infix    "cdot"
  | Actplus   -> Infix    "plus_arrow"
  | Prime     -> Postfix  "prime"
  | _         -> failwith "Translation failure: unknown built-in operator"

let translate_operator_declaration (name : string) (arity : int) : ts_node = {
    name = "operator_declaration";
    children =
    let op = str_to_op name in
    let symbol = op_to_node Declaration op in
    match op with
    | Prefix _ -> [
      Field ("name", symbol);
      leaf "placeholder"
    ]
    | Infix _ -> [
      leaf "placeholder";
      Field ("name", symbol);
      leaf "placeholder"
    ]
    | Postfix _ -> [
      leaf "placeholder";
      Field ("name", symbol);
    ]
    | Named _ -> (Field ("name", symbol)) :: (repeat arity (field_leaf "parameter" "placeholder"))
    | ProofStepId -> failwith "Translation failure: Proof Step ID not allowed as operator declaration"
  }

let translate_extends (tree : Util.hints) : field_or_node list =
  match tree with
  | [] -> []
  | _ -> [(Node {
    name = "extends";
    children = (List.map (fun _ -> leaf "identifier_ref") tree)
  })]

let translate_constant_decl ((name, shape) : (Util.hint * Expr.T.shape)) : field_or_node =
  match shape with
  | Shape_expr -> leaf "identifier"
  | Shape_op arity -> Node (translate_operator_declaration name.core arity)

let translate_variable_decl (_ : Util.hint) : field_or_node =
  leaf "identifier"

let translate_recursive_decl ((name, shape) : (Util.hint * Expr.T.shape)) : field_or_node =
  match shape with
  | Shape_expr -> field_leaf "name" "identifier"
  | Shape_op arity -> Node (translate_operator_declaration name.core arity)

let translate_operator_parameter ((name, shape) : Util.hint * Expr.T.shape) : field_or_node =
  match shape with
  | Shape_expr -> field_leaf "parameter" "identifier"
  | Shape_op arity -> Field ("parameter", translate_operator_declaration name.core arity)

let translate_number (_number : string) (decimal : string) : ts_node =
  if String.empty = decimal
  then leaf_node "nat_number"
  else leaf_node "real_number"

(** For expressions like \A x, y \in Nat : f(x, y), the first x will have
    bound_domain variant Domain with an associated expression corresponding
    to the set being enumerated, and the second variable y will have
    bound_domain variant Ditto without any associated domain information;
    this function regroups these into a list of identifiers underneath a
    single set expression. It is different from the unditto function which
    clones the set expression into the y variable bound_domain.
*)
let group_bounds (bounds : Expr.T.bound list) : (ts_node list * Expr.T.expr) list =
  let (final_groups, _) = List.fold_right (fun ((_, _, domain) : Expr.T.bound) ((groups, partial_group) : ((ts_node list * Expr.T.expr) list) * ts_node list) ->
    match domain with
    | Ditto -> (groups, leaf_node "identifier" :: partial_group)
    | Domain expr -> ((leaf_node "identifier" :: partial_group, expr) :: groups, [])
    | No_domain -> failwith "Translation failure: encountered unbounded domain when grouping bounds"
  ) bounds ([], [])
  in final_groups

let group_tuple_bounds (bounds : Expr.T.tuply_bound list) : (ts_node list * Expr.T.expr) list =
  let (final_groups, _) = List.fold_right (fun ((names, domain) : Expr.T.tuply_bound) ((groups, partial_group) : ((ts_node list * Expr.T.expr) list) * ts_node list) ->
    match names, domain with
    | (Bound_name _, Ditto) -> (groups, leaf_node "identifier" :: partial_group)
    | (Bound_name _, Domain expr) -> ((leaf_node "identifier" :: partial_group, expr) :: groups, [])
    | (Bound_names names, Domain expr) -> (
        let tuple = {
          name = "tuple_of_identifiers";
          children = List.flatten [
            [leaf "langle_bracket"];
            List.map (fun _ -> leaf "identifier") names;
            [leaf "rangle_bracket"];
          ]
        } in ([tuple], expr) :: groups, [])
    | (Bound_names _, Ditto) -> failwith "Translation failure: combination of multiple bound names and ditto bound is never used"
    | (_, No_domain) -> failwith "Translation failure: tuple quantifiers must have a domain; this should not be representable"
  ) bounds ([], [])
  in final_groups

(** Translates the substitution component of INSTANCE statements like s <- expr *)
let rec translate_substitution ((hint, expr) : (Util.hint * Expr.T.expr)) : field_or_node =
  Node {
    name = "substitution";
    children = [
      Node (hint.core |> str_to_op |> op_to_node Reference);
      leaf "gets";
      Node (translate_expr expr)
    ]
  }

(** Translates statements like INSTANCE M WITH s1 <- e1, s2 <- e2 *)
and translate_instance (instance : Expr.T.instance) : ts_node = {
  name = "instance";
  children = List.flatten [
    [leaf "identifier_ref"];
    List.map translate_substitution instance.inst_sub
  ]
}

and translate_cross_product (exprs : Expr.T.expr list) : ts_node =
  match exprs with
  | [] -> failwith "Translation failure: empty cross product"
  | hd :: tl -> List.fold_left (
    fun lhs rhs -> {
      name = "bound_infix_op";
      children = [
        Field ("lhs", lhs);
        field_leaf "symbol" "times";
        Field ("rhs", translate_expr rhs);
      ]
    }) (translate_expr hd) tl


(** Subexpression selectors. The core difficulty with this translation is
    that TLAPM groups the selectors as first_expr :: selectors, while the
    output format expects selectors :: final_op. Depending on the nature of
    the final op, the output format is either a prefixed_op (if the final op
    is an operator) or a subexpression (if the final op is some kind of tree
    navigation construct like @ or :). Thus this is quite a complicated
    translation, with information being moved multiple levels up or down the
    tree.
*)
and translate_subexpression (expr : Expr.T.expr) (selectors : Expr.T.sel list) : ts_node =
  if selectors = [] then translate_expr expr else
  let translate_subexpression_component (name : string) (args : Expr.T.expr list) : ts_node =
    let op = name |> str_to_op in
    match args with
    (** If no args, then either this is a naked reference to a symbolic op
        that ordinarily takes arguments (prefix, infix, or postfix), or it
        is a bound operator that takes no arguments.
    *)
    | [] -> op_to_node Reference op
    (** If there are args, then this is either a standard invocation of a
        bound operator, or a nonfix invocation of a prefix, infix, or postfix
        operator. Ordinarily the TLAPM parse tree does not disambiguate
        between nonfix and standard-fix invocations of operators, but here we
        know it must be nonfix like +(1, 2) as that is the only way to invoke
        these operators when they are defined in other modules imported using
        M == INSTANCE ModuleName.
    *)
    | args -> (match op with
      | Named _ -> {
          name = "bound_op";
          children = List.flatten [
            [Field ("name", (op_to_node Reference op))];
            List.map (fun arg -> Field ("parameter", (translate_expr arg))) args
          ]
        }
      | _ -> {
        name = "bound_nonfix_op";
        children = List.flatten [
          [Field ("symbol", (op_to_node Reference op))];
          node_list_map translate_expr args
        ]
      }
    )
  in let as_wrapped_subexpr_component (component : ts_node) : ts_node =
      {name = "subexpr_component"; children = [Node component]}
  in let translate_selector ?(wrap_subexpr_component=true) (selector : Expr.T.sel) : ts_node =
    match selector with
    | Sel_down -> {name = "subexpr_tree_nav"; children = [leaf "colon"]}
    | Sel_num _num -> {name = "subexpr_tree_nav"; children = [leaf "child_id"]}
    | Sel_left -> {name = "subexpr_tree_nav"; children = [leaf "langle_bracket"]}
    | Sel_right -> {name = "subexpr_tree_nav"; children = [leaf "rangle_bracket"]}
    | Sel_at -> {name = "subexpr_tree_nav"; children = [leaf "address"]}
    | Sel_inst exprs -> {name = "subexpr_tree_nav"; children = [Node {name = "operator_args"; children = node_list_map translate_expr exprs}]}
    | Sel_lab (name, args) ->
      let component = translate_subexpression_component name args in
      if wrap_subexpr_component then as_wrapped_subexpr_component component else component
  in let prefix = take (max ((List.length selectors) - 1) 0) selectors in
  let final_op = last selectors in
  (** The final op decides whether this is a prefixed_op or a subexpression. *)
  match final_op with
  | Sel_lab (_name, _args) -> {
      name = "prefixed_op";
      children = [
        Field ("prefix", {
          name = "subexpr_prefix";
          children = List.flatten [
            [Node (as_wrapped_subexpr_component (translate_expr expr))];
            node_list_map translate_selector prefix;
          ]
        });
        Field ("op", translate_selector ~wrap_subexpr_component:false final_op);
      ]
    }
  | _ -> {
      name = "subexpression";
      children = [
        Node {
          name = "subexpr_prefix";
          children = List.flatten [
            [let node = translate_expr expr in
              if node.name = "proof_step_ref"
              then Node node
              else Node (as_wrapped_subexpr_component node)];
            node_list_map translate_selector prefix;
          ]
        };
        Node (translate_selector final_op);
      ]
    }

(** Translate conjunction & disjunction lists like
  /\ e1
  /\ e2
  /\ e3
*)
and translate_jlist (bullet : Expr.T.bullet) (juncts : Expr.T.expr list) : ts_node =
  let jtype =
    match bullet with
    | And -> "conj"
    | Or -> "disj"
    | Refs -> failwith "Translation undefined for 'Refs' jlist bullet type"
  in {
    name = jtype ^ "_list";
    children = List.map (fun expr -> Node {
      name = jtype ^ "_item";
      children = [leaf ("bullet_" ^ jtype); Node (translate_expr expr)]
    }) juncts
  }

and translate_quantifier_bound ((names, domain) : (ts_node list * Expr.T.expr)) : ts_node = {
    name = "quantifier_bound";
    children = List.flatten [
      field_list "intro" names;
      [leaf "set_in"];
      [Field ("set", translate_expr domain)]
    ]
  }

and translate_quantifier_bounds (bounds : Expr.T.bound list) : ts_node list =
  bounds |> group_bounds |> List.map translate_quantifier_bound

and translate_tuple_quantifier_bounds (bounds : Expr.T.tuply_bound list) : ts_node list =
  bounds |> group_tuple_bounds |> List.map translate_quantifier_bound

and translate_case_arm (index : int) ((pred, expr) : Expr.T.expr * Expr.T.expr) : field_or_node list =
  let case = Node {
    name = "case_arm";
    children = [
      Node (translate_expr pred);
      leaf "case_arrow";
      Node (translate_expr expr);
    ]
  } in match index with
  | 0 -> [case]
  | _ -> [leaf "case_box"; case]

and translate_default_arm (default : Expr.T.expr option) : field_or_node list =
  match default with
  | None -> []
  | Some expr -> [
    leaf "case_box";
    Node {
      name = "other_arm";
      children = [
        leaf "case_arrow";
        Node (translate_expr expr)
      ]
    }
  ]

and translate_case (cases : (Expr.T.expr * Expr.T.expr) list) (default : Expr.T.expr option) : ts_node = {
  name = "case";
  children = List.flatten [
    List.mapi translate_case_arm cases |> List.flatten;
    translate_default_arm default
  ]
}

and translate_bound_op (callee : Expr.T.expr) (args : Expr.T.expr list) : ts_node =
  let op : operator =
    match callee.core with
    | Opaque op -> str_to_op op
    | Internal builtin -> builtin_to_op builtin
    | _ -> failwith "Translation failure: bound operator callee must be a named operator or built-in"
  in match op with
  | Prefix op -> {
    name = "bound_prefix_op";
    children = [
      field_leaf "symbol" op;
      Field ("rhs", translate_expr (List.hd args))
    ]
  }
  | Infix op -> {
    name = "bound_infix_op";
    children = [
      Field ("lhs", translate_expr (List.nth args 0));
      field_leaf "symbol" op;
      Field ("rhs", translate_expr (List.nth args 1));
    ]
  }
  | Postfix op -> {
    name = "bound_postfix_op";
    children = [
      Field ("lhs", translate_expr (List.hd args));
      field_leaf "symbol" op;
    ]
  }
  | Named _name -> {
    name = "bound_op";
    children = List.flatten [
      [field_leaf "name" "identifier_ref"];
      List.map (fun arg -> Field ("parameter", (translate_expr arg))) args
    ]
  }
  | ProofStepId -> failwith "Translation failure: proof Step ID not allowed as bound operator"

and translate_lambda (params : (Util.hint * Expr.T.shape) list) (expr : Expr.T.expr) : ts_node = {
  name = "lambda";
  children = List.flatten [
    List.map (fun _ -> leaf "identifier") params;
    [Node (translate_expr expr)]
  ]
}

and translate_parentheses (expr : Expr.T.expr) (pform : Expr.T.pform) : ts_node =
  match pform.core with
  | Syntax -> {
    name = "parentheses";
    children = [Node (translate_expr expr)]
  }
  | Nlabel (_label_name, params) -> {
    name = "label";
    children = List.flatten [
      [field_leaf "name" "identifier"];
      List.map (fun _ -> field_leaf "parameter" "identifier_ref") params;
      [leaf "label_as"];
      [Field ("expression", translate_expr expr)]
    ]
  }
  | Xlabel (_label_name, _indices) -> {
    name = "inner_assume_prove";
    children = [leaf "identifier"; leaf "label_as"; Node (translate_expr expr)]
  }

and translate_set_filter (_name : Util.hint) (set : Expr.T.expr) (filter : Expr.T.expr) : ts_node = {
  name = "set_filter";
  children = [
    Field ("generator", {
      name = "quantifier_bound";
      children = [
        field_leaf "intro" "identifier";
        leaf "set_in";
        Field ("set", translate_expr set);
      ]
    });
    Field ("filter", translate_expr filter)
  ]
}

and translate_tuple_of_identifiers (names : Util.hint list) : ts_node = {
    name = "tuple_of_identifiers";
    children = List.flatten [
      [leaf "langle_bracket"];
      List.map (fun _ -> leaf "identifier") names;
      [leaf "rangle_bracket"];
    ]
  }

and translate_tuple_set_filter (names : Util.hint list) (set : Expr.T.expr) (filter : Expr.T.expr) : ts_node = {
  name = "set_filter";
  children = [
    Field ("generator", {
      name = "quantifier_bound";
      children = [
        Field ("intro", translate_tuple_of_identifiers names);
        leaf "set_in";
        Field ("set", translate_expr set)
      ]
    });
    Field ("filter", translate_expr filter);
  ]
}

and translate_set_map (map : Expr.T.expr) (bounds : Expr.T.bound list) : ts_node = {
  name = "set_map";
  children = List.flatten [
    [Field ("map", translate_expr map)];
    field_list "generator" (translate_quantifier_bounds bounds);
  ]
}

and translate_tuple_set_map (map : Expr.T.expr) (bounds : Expr.T.tuply_bound list) : ts_node =
  let bounds = Expr.T.unditto_tuply bounds in {
  name = "set_map";
  children = List.flatten [
    [Field ("map", translate_expr map)];
    bounds |> translate_tuple_quantifier_bounds |> field_list "generator";
  ]
}

and is_bound (bounds : Expr.T.bound list) : bool =
  List.for_all (fun (_, _, domain) -> match (domain : Expr.T.bound_domain) with | No_domain -> false | _ -> true ) bounds

and translate_quantification (quantifier : Expr.T.quantifier) (bounds : Expr.T.bound list) (body : Expr.T.expr) : ts_node =
  if is_bound bounds then {
    name = "bounded_quantification";
    children = List.flatten [
      [field_leaf "quantifier" (match quantifier with | Forall -> "forall" | Exists -> "exists")];
      bounds |> translate_quantifier_bounds |> field_list "bound";
      [Field ("expression", translate_expr body)];
    ]
  } else {
    name = "unbounded_quantification";
    children = List.flatten [
      [field_leaf "quantifier" (match quantifier with | Forall -> "forall" | Exists -> "exists")];
      List.map (fun _ -> field_leaf "intro" "identifier") bounds;
      [Field ("expression", translate_expr body)];
    ]
  }

and translate_tuple_bounded_quantification (quantifier : Expr.T.quantifier) (bounds : Expr.T.tuply_bound list) (body : Expr.T.expr) : ts_node = {
  name = "bounded_quantification";
  children = List.flatten [
    [field_leaf "quantifier" (match quantifier with | Forall -> "forall" | Exists -> "exists")];
    bounds |> translate_tuple_quantifier_bounds |> field_list "bound";
    [Field ("expression", translate_expr body)];
  ]
}

and translate_temporal_quantification (quantifier : Expr.T.quantifier) (names : Util.hints) (body : Expr.T.expr) : ts_node = {
  name = "unbounded_quantification";
  children = List.flatten [
    [field_leaf "quantifier" (match quantifier with | Forall -> "temporal_forall" | Exists -> "temporal_exists")];
    List.map (fun _ -> field_leaf "intro" "identifier") names;
    [Field ("expression", translate_expr body)];
  ]
}

and translate_choose (_name : Util.hint) (set : Expr.T.expr option) (body : Expr.T.expr) : ts_node = {
  name = "choose";
  children = List.flatten [
    [field_leaf "intro" "identifier"];
    (match set with | Some expr -> [leaf "set_in"; Field ("set", translate_expr expr)] | None -> []);
    [Field ("expression", translate_expr body)]
  ]
}

and translate_tuple_choose (names : Util.hint list) (set : Expr.T.expr option) (body : Expr.T.expr) : ts_node = {
  name = "choose";
  children = List.flatten [
    [Field ("intro", translate_tuple_of_identifiers names)];
    (match set with | Some expr -> [leaf "set_in"; Field ("set", translate_expr expr)] | None -> []);
    [Field ("expression", translate_expr body)]
  ]
}

and translate_step_expr (mode : Expr.T.modal_op) (expr : Expr.T.expr) (sub : Expr.T.expr) : ts_node =
  match mode with
  | Box -> {
    name = "step_expr_or_stutter";
    children = [Node (translate_expr expr); Node (translate_expr sub)]
  }
  | Dia -> {
    name = "step_expr_no_stutter";
    children = [
      leaf "langle_bracket";
      Node (translate_expr expr);
      leaf "rangle_bracket_sub";
      Node (translate_expr sub);
    ]
  }

and translate_except (fn : Expr.T.expr) (excepts : (Expr.T.expoint list * Expr.T.expr) list) =
  let translate_except_update_specifier (except_specifier : Expr.T.expoint) =
    match except_specifier with
    | Except_dot _record_field_name -> {
      name = "except_update_record_field";
      children = [leaf "identifier_ref"]
    }
    | Except_apply expr -> {
      name =  "except_update_fn_appl";
      children = [Node (translate_expr expr)]
    }
  in let translate_except_update ((except_specifiers, new_val) : Expr.T.expoint list * Expr.T.expr) = {
    name = "except_update";
    children = [
      Field ("update_specifier", {
        name = "except_update_specifier";
        children = node_list_map translate_except_update_specifier except_specifiers
      });
      Field ("new_val", translate_expr new_val)
    ]
  } in {
    name = "except";
    children = List.flatten [
      [Field ("expr_to_update", translate_expr fn)];
      node_list_map translate_except_update excepts
    ]
  }

and translate_use_body (usable : Proof.T.usable) : ts_node =
  let translate_def (def : Proof.T.use_def Property.wrapped) : ts_node =
    match def.core with
    | Dvar name -> name |> str_to_op |> op_to_node Reference
    | Dx _ -> failwith "Translation undefined for 'Dx' use definition"
  in {
    name = "use_body";
    children = List.flatten [
      (match usable.facts with
      | [] -> []
      | facts -> [Node {
        name = "use_body_expr";
        children = node_list_map translate_expr facts
      }]);
      (match usable.defs with
      | [] -> []
      | defs -> [Node {
        name = "use_body_def";
        children = node_list_map translate_def defs
      }]);
    ]
  }

and translate_use_or_hide (usable : Proof.T.usable) : ts_node = {
  name = "use_or_hide";
  children = [Node (translate_use_body usable)]
}

(** Top-level translation method for all expression types. *)
and translate_expr (expr : Expr.T.expr) : ts_node =
  match expr.core with
  | Num (number, decimal) -> translate_number number decimal
  | String str -> translate_string str
  | Opaque id -> id |> str_to_op |> op_to_node Reference
  | Internal internal -> internal |> builtin_to_op |> op_to_node Reference
  | List (bullet, juncts) -> translate_jlist bullet juncts
  | Product exprs -> translate_cross_product exprs
  | Apply (callee, args) -> translate_bound_op callee args
  | Parens (expr, pform) -> translate_parentheses expr pform
  | Lambda (params, expr) -> translate_lambda params expr
  | SetEnum exprs -> {name = "finite_set_literal"; children = node_list_map translate_expr exprs }
  | SetSt (name, set, filter) -> translate_set_filter name set filter
  | SetStTuply (names, set, filter) -> translate_tuple_set_filter names set filter
  | SetOf (map, bounds) -> translate_set_map map bounds
  | SetOfTuply (map, bounds) -> translate_tuple_set_map map bounds
  | Quant (quantifier, bounds, expr) -> translate_quantification quantifier bounds expr
  | QuantTuply (quantifier, bounds, expr) -> translate_tuple_bounded_quantification quantifier bounds expr
  | Tquant (quantifier, hints, expr) -> translate_temporal_quantification quantifier hints expr
  | Choose (name, set, expr) -> translate_choose name set expr
  | ChooseTuply (names, set, expr) -> translate_tuple_choose names set expr
  | Except (fn, excepts) -> translate_except fn excepts
  | At (_from_except) -> leaf_node "prev_func_val"
  | Sub (mode, expr, sub) -> translate_step_expr mode expr sub
  | Tsub (mode, expr, sub) -> {
    name = "bound_prefix_op";
    children = [
      Field ("symbol", (match mode with | Box -> leaf_node "always" | Dia -> leaf_node "eventually"));
      Field ("rhs", translate_step_expr mode expr sub);
    ];
  }
  | Fair (_op, sub, expr) -> {
    name = "fairness";
    children = [
      Node (translate_expr sub);
      Node (translate_expr expr);
    ]
  }
  | Arrow (domain, range) -> {
    name = "set_of_functions";
    children = [
      Node (translate_expr domain);
      leaf "maps_to";
      Node (translate_expr range);
    ]
  }
  | Fcn (bounds, expr) -> {
    name = "function_literal";
    children = List.flatten [
      bounds |> translate_quantifier_bounds |> node_list;
      [leaf "all_map_to"];
      [Node (translate_expr expr)]
    ]
  }
  | FcnTuply (bounds, expr) -> {
    name = "function_literal";
    children = List.flatten [
      bounds |> translate_tuple_quantifier_bounds |> node_list;
      [leaf "all_map_to"];
      [Node (translate_expr expr)]
    ]
  }
  | FcnApp (fn_expr, arg_exprs) -> {
    name = "function_evaluation";
    children = List.flatten [
      [Node (translate_expr fn_expr)];
      node_list_map translate_expr arg_exprs
    ]
  }
  | Let (definitions, expr) ->
    (* RECURSIVE declarations inside a LET are represented as leading
       Recursive defns in the same list as the LET's other definitions, but
       (mirroring the module-level Recursives unit) the syntax corpus expects
       them grouped into a single "definitions:"-labeled recursive_declaration
       node ahead of the other definitions, not translated as if each were a
       definition of its own. *)
    let is_recursive (defn : Expr.T.defn) = match defn.core with
      | Recursive _ -> true
      | _ -> false
    in let (recursive_defns, other_defns) = List.partition is_recursive definitions
    in let recursive_decl (defn : Expr.T.defn) = match defn.core with
      | Recursive (name, shape) -> translate_recursive_decl (name, shape)
      | _ -> assert false
    in {
      name = "let_in";
      children = List.flatten [
        (if recursive_defns = [] then [] else [Field ("definitions", {
          name = "recursive_declaration";
          children = List.map recursive_decl recursive_defns
        })]);
        field_list_map "definitions" translate_operator_definition other_defns;
        [Field ("expression", (translate_expr expr))]
      ]
    }
  | Tuple expr_ls -> {
    name = "tuple_literal";
    children = [leaf "langle_bracket"] @ (node_list_map translate_expr expr_ls) @ [leaf "rangle_bracket"]
  }
  | Rect fields -> {
    name = "set_of_records";
    children = List.flatten (List.map (fun (_, expr) -> [leaf "identifier"; Node (translate_expr expr)]) fields)
  }
  | Record fields -> {
    name = "record_literal";
    children = List.flatten (List.map (fun (_, expr) -> [leaf "identifier"; leaf "all_map_to"; Node (translate_expr expr)]) fields)
  }
  | Dot (expr, _) -> {
    name = "record_value";
    children = [Node (translate_expr expr); leaf "identifier_ref"]
  }
  | If (i, t, e) -> {
    name = "if_then_else";
    children = [
      Field ("if", translate_expr i);
      Field ("then", translate_expr t);
      Field ("else", translate_expr e);
    ]
  }
  | Case (cases, other) -> translate_case cases other
  | Bang (expr, selectors) -> translate_subexpression expr selectors
  | Sequent sequent -> translate_assume_prove sequent
  | Ix _ -> failwith "Translation undefined for 'Ix' expression"
  | With (_, _) -> failwith "Translation undefined for 'With' expression"

and translate_operator_definition (defn : Expr.T.defn) : ts_node =
  match defn.core with
  | Recursive (_name, _shape) -> leaf_node "recursive_ph"
  | Operator (name, expr) -> (
    match expr.core with
    (* Operators with parameters are represented by a LAMBDA expression. *)
    | Lambda (params, expr) ->
      let parameter = field_leaf "parameter" "identifier" in
      let op = str_to_op name.core in
      let opdef = match op with
      | Prefix _ -> [Field ("name", op_to_node Declaration op); parameter]
      | Infix _ -> [parameter; Field ("name", op_to_node Declaration op); parameter]
      | Postfix _ -> [parameter; Field ("name", op_to_node Declaration op)]
      | Named _op_name -> Field ("name", op_to_node Declaration op)
        :: List.map (fun (param_op_name, shape : Util.hint * Expr.T.shape) ->
          match shape with
          | Shape_expr -> parameter
          | Shape_op arity -> Field ("parameter", translate_operator_declaration param_op_name.core arity)
        ) params
      | ProofStepId -> failwith "Translation failure: proof Step ID not allowed in operator definition"
      in {
      name = "operator_definition";
      children = List.flatten [
        opdef;
        [leaf "def_eq"];
        [Field ("definition", (translate_expr expr))]
      ]
    }
    (* Function definitions are represented by a function literal. *)
    | Fcn (bounds, expr) -> {
      name = "function_definition";
      children = List.flatten [
        [field_leaf "name" "identifier"];
        bounds |> translate_quantifier_bounds |> node_list;
        [leaf "def_eq"];
        [Field ("definition", translate_expr expr)]
      ]
    }
    (* Operators without parameters are represented by a non-LAMBDA expression. *)
    | _ -> {
      name = "operator_definition";
      children = [
        Field ("name", (as_specific_name Declaration name.core));
        leaf "def_eq";
        Field ("definition", translate_expr expr)
      ]
    }
  )
  | Instance (_hint, instance) -> {
    name = "module_definition";
    children = List.flatten [
      [field_leaf "name" "identifier"];
      [leaf "def_eq"];
      [Field ("definition", (translate_instance instance))];
    ]
  }
  | Bpragma _ -> assert false

and translate_assumption (name : Util.hint option) (expr : Expr.T.expr) : field_or_node list =
  List.flatten [
    if Option.is_some name then [field_leaf "name" "identifier"; leaf "def_eq"] else [];
    [Node (translate_expr expr)]
  ]

and translate_theorem (name : Util.hint option) (sequent : Expr.T.sequent) (_level : int) (proof1 : Proof.T.proof) (_proof2 : Proof.T.proof) (_summary : Module.T.summary) : field_or_node list =
  List.flatten [
    if Option.is_some name then [field_leaf "name" "identifier"; leaf "def_eq"] else [];
    [Field ("statement", translate_assume_prove sequent)];
    match translate_proof proof1 with
    | Some proof -> [Field ("proof", proof)]
    | None -> []
  ]

and translate_assume_prove (sequent : Expr.T.sequent) : ts_node =
  let translate_hypothesis (hyp : Expr.T.hyp) : ts_node =
    match hyp.core with
    | Fresh (name, shape, kind, domain) -> {
      name = "new";
      children = List.flatten [
        (match kind with | Unknown -> [] | _ -> [leaf "statement_level"]);
        match shape with
        | Shape_expr -> leaf "identifier" :: (
          match domain with
          | Unbounded -> []
          | Bounded (set, _visibility) -> [leaf "set_in"; Node (translate_expr set)]
        )
        | Shape_op arity -> [Node (translate_operator_declaration name.core arity)]
      ]
    }
    | FreshTuply (_hints, _hdom) -> failwith "Translation error: NEW tuples in ASSUME/PROVE blocks are invalid"
    (* The Flex variant results from ASSUME NEW VARIABLE x *)
    | Flex _name -> {name = "new"; children = [leaf "statement_level"; leaf "identifier"]}
    | Defn (_defn, _where, _visiblity, _export) -> failwith "Translation undefined for 'Defn' hypothesis type"
    | Fact (expr, _visibility, _time) -> (
      match expr.core with
      | Sequent _ -> {
        name = "inner_assume_prove";
        children = [Node (translate_expr expr)]
      }
      | _ -> translate_expr expr
    )
  in match Tlapm_lib__Deque.to_list sequent.context with
  (* No assumptions; this is a simple expression. *)
  | [] -> translate_expr sequent.active
  (* This is an ASSUME/PROVE statement with multiple assumptions. *)
  | hypotheses -> {
    name = "assume_prove";
    children = List.append
      (field_list_map "assumption" translate_hypothesis hypotheses)
      [Field ("conclusion", translate_expr sequent.active)]
  }

and translate_suffices_proof_step (sequent : Expr.T.sequent) (proof : Proof.T.proof) : ts_node = {
  name = "suffices_proof_step";
  children = List.flatten [
    [Node (translate_assume_prove sequent)];
    match translate_proof proof with
    | Some node -> [Node node]
    | None -> []
  ]
}

and translate_define_proof_step (definitions : Expr.T.defn list) : ts_node = {
  name = "definition_proof_step";
  children = node_list_map translate_operator_definition definitions
}

and translate_have_proof_step (expr : Expr.T.expr) : ts_node = {
  name = "have_proof_step";
  children = [Node (translate_expr expr)]
}

and translate_witness_proof_step (exprs : Expr.T.expr list) : ts_node = {
  name = "witness_proof_step";
  children = node_list_map translate_expr exprs
}

and translate_case_proof_step (expr : Expr.T.expr) (proof : Proof.T.proof) : ts_node = {
  name = "case_proof_step";
  children = List.flatten [
    [Node (translate_expr expr)];
    match translate_proof proof with
    | Some node -> [Node node]
    | None -> []
  ]
}

and translate_take_proof_step (bounds : Expr.T.bounds) : ts_node = {
  name = "take_proof_step";
  children =
    if is_bound bounds
    then bounds |> group_bounds |> node_list_map translate_quantifier_bound
    else List.map (fun _ -> leaf "identifier") bounds;
}

and translate_take_tuple_proof_step (bounds : Expr.T.tuply_bounds) : ts_node = {
  name = "take_proof_step";
  children = bounds |> group_tuple_bounds |> node_list_map translate_quantifier_bound
}

and translate_pick_proof_step (bounds : Expr.T.bounds) (expr : Expr.T.expr) (proof : Proof.T.proof) : ts_node = {
  name = "pick_proof_step";
  children = List.flatten [
    if is_bound bounds
    then bounds |> group_bounds |> node_list_map translate_quantifier_bound
    else List.map (fun _ -> leaf "identifier") bounds;
    [Node (translate_expr expr)];
    match translate_proof proof with
    | Some node -> [Node node]
    | None -> []
  ]
}

and translate_pick_tuple_proof_step (bounds : Expr.T.tuply_bounds) (expr : Expr.T.expr) (proof : Proof.T.proof) : ts_node = {
  name = "pick_proof_step";
  children = List.flatten [
    bounds |> group_tuple_bounds |> node_list_map translate_quantifier_bound;
    [Node (translate_expr expr)];
    match translate_proof proof with
    | Some node -> [Node node]
    | None -> []
  ]
}

and translate_proof_step (step : Proof.T.step) : ts_node = {
  name = "proof_step";
  children = [
    Node (translate_proof_step_id Declaration);
    Node (match step.core with
    | Suffices (sequent, proof) -> translate_suffices_proof_step sequent proof
    | Assert (sequent, proof) -> translate_suffices_proof_step sequent proof
    | Use (usable, _visility) -> translate_use_or_hide usable
    | Hide usable -> translate_use_or_hide usable
    | Define definitions -> translate_define_proof_step definitions
    | Have expr -> translate_have_proof_step expr
    | Witness exprs -> translate_witness_proof_step exprs
    | Take bounds -> translate_take_proof_step bounds
    | TakeTuply bounds -> translate_take_tuple_proof_step bounds
    | Pcase (expr, proof) -> translate_case_proof_step expr proof
    | Pick (bounds, expr, proof) -> translate_pick_proof_step bounds expr proof
    | PickTuply (bounds, expr, proof) -> translate_pick_tuple_proof_step bounds expr proof
    | Forget _ -> failwith "Translation undefined for 'Forget' proof step type"
  )]}

and translate_qed_step (qed_step : Proof.T.qed_step) : ts_node = {
  name = "qed_step";
  children = List.flatten [
    [Node (translate_proof_step_id Declaration)];
    match qed_step.core with
    | Qed proof -> (
      match translate_proof proof with
      | Some node -> [Node node]
      | None -> []
    )
  ]
}

and translate_non_terminal_proof (steps : Proof.T.step list) (qed_step : Proof.T.qed_step) : ts_node = {
  name = "non_terminal_proof";
  children = List.append
    (node_list_map translate_proof_step steps)
    [Node (translate_qed_step qed_step)]
}

and translate_proof (proof : Proof.T.proof) : ts_node option =
  match proof.core with
  | Obvious -> Some (leaf_node "terminal_proof")
  | Omitted omission -> (
    match omission with
    | Implicit -> None
    | Explicit -> Some (leaf_node "terminal_proof")
    | Elsewhere _ -> failwith "Translation undefined for 'Elsewhere' Omitted proof type"
  )
  | By (usable, _) -> Some {
    name = "terminal_proof";
    children = [Node (translate_use_body usable)]
  }
  | Steps (steps, qed_step) -> Some (translate_non_terminal_proof steps qed_step)
  | Error msg -> failwith ("Translation failure: proof type error " ^ msg)

and translate_module (tree : Module.T.mule) : ts_node = {
  name = "module";
  children = List.flatten [
    [leaf "header_line"];
    [field_leaf "name" "identifier"];
    [leaf "header_line"];
    translate_extends tree.core.extendees;
    List.map translate_unit tree.core.body;
    [leaf "double_line"];
  ]
}

and translate_unit (unit : Module.T.modunit) : field_or_node =
  match unit.core with
  | Constants ls -> Node {
    name = "constant_declaration";
    children = List.map translate_constant_decl ls
  }
  | Variables ls -> Node {
    name = "variable_declaration";
    children = List.map translate_variable_decl ls
  }
  | Recursives ls -> Node {
    name = "recursive_declaration";
    children = List.map translate_recursive_decl ls
  }
  | Definition (defn, _visibility, _wheredef, export) -> (
    match export with
    | Local -> Node {
      name = "local_definition";
      children = [Node (translate_operator_definition defn)]
    }
    | Export -> Node (translate_operator_definition defn)
  )
  | Axiom (hint, expr) -> Node {
    name = "assumption";
    children = translate_assumption hint expr
  }
  | Theorem (hint, sequent, level, proof1, proof2, summary) -> Node {
    name = "theorem";
    children = translate_theorem hint sequent level proof1 proof2 summary
  }
  | Submod mule -> Node (translate_module mule)
  | Mutate (`Use _, usable) -> Node (translate_use_or_hide usable)
  | Mutate (`Hide, usable) -> Node (translate_use_or_hide usable)
  | Anoninst (instance, Local) -> Node {
      name = "local_definition";
      children = [Node (translate_instance instance)]
    }
  | Anoninst (instance, Export) -> Node (translate_instance instance)

let translate_tla_source_file (tree : Module.T.mule) : ts_node = {
    name = "source_file";
    children = [Node (translate_module tree)]
  }
