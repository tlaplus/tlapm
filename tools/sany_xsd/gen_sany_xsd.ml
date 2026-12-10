(* Reads SANY's XML schema (sany.xsd) and prints an OCaml module listing the
   names of the elements whose type is xs:integer, either directly or as the
   base of a restriction (as for level and kind). The SANY XML reader
   (src/sany/xml.ml) uses it to know which text to read as integers.

   Since the reader types text by element name, an element declared with an
   integer type in one place and another type elsewhere is an error. *)

let xs = "http://www.w3.org/2001/XMLSchema"

type tree = Element of string * (string * string) list * tree list | Data

let read_schema (file : string) : tree =
  In_channel.with_open_bin file (fun ic ->
    let input = Xmlm.make_input ~strip:true (`Channel ic) in
    let el (((ns, name), attrs) : Xmlm.tag) children =
      let name = if ns = xs then name else ns ^ ":" ^ name in
      Element (name, List.map (fun ((_, n), v) -> (n, v)) attrs, children)
    in
    snd (Xmlm.input_doc_tree ~el ~data:(fun _ -> Data) input))

(* The simple type of an element declaration: its type attribute, or the base
   of the restriction of its inline simple type. [None] for complex types. *)
let simple_type (attrs : (string * string) list) (children : tree list) : string option =
  match List.assoc_opt "type" attrs with
  | Some t -> Some t
  | None ->
    List.find_map (function
      | Element ("simpleType", _, cs) ->
        List.find_map (function
          | Element ("restriction", a, _) -> List.assoc_opt "base" a
          | _ -> None) cs
      | _ -> None) children

let rec declarations (acc : (string * string option) list) (t : tree) =
  match t with
  | Data -> acc
  | Element (tag, attrs, children) ->
    let acc =
      match tag, List.assoc_opt "name" attrs with
      | "element", Some name -> (name, simple_type attrs children) :: acc
      | _ -> acc
    in
    List.fold_left declarations acc children

let () =
  let decls = declarations [] (read_schema Sys.argv.(1)) in
  let is_integer = function Some "xs:integer" -> true | _ -> false in
  let integers =
    decls |> List.filter (fun (_, t) -> is_integer t) |> List.map fst
    |> List.sort_uniq String.compare
  in
  List.iter (fun (name, t) ->
    if List.mem name integers && not (is_integer t) then begin
      Printf.eprintf "%s: element %s is declared both as xs:integer and as %s\n"
        Sys.argv.(1) name (Option.value t ~default:"a complex type");
      exit 1
    end) decls;
  print_endline "(* Generated from doc/web/sany.xsd by tools/sany_xsd. *)";
  print_endline "";
  print_endline "(** The elements of SANY's XML schema whose type is xs:integer. *)";
  print_endline "let integer_elements = [";
  List.iter (Printf.printf "  %S;\n") integers;
  print_endline "]"
