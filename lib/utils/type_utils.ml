open Syntax

exception Type_utils_bug of string

exception Meet_undefined

exception Destruct_undefined of string

(* for ty *)

(** Returns true if the given argument is a ground type. Othewise returns false. *)
let rec is_ground = function
  | TyInt | TyBool | TyUnit | TyFloat | TyChar | TyString | TyDummy -> true (* base type *)
  | TyFun (TyDyn, TyDyn) -> true    (* ★ → ★ *)
  | TyList TyDyn -> true
  | TyTuple us when List.for_all (fun u -> u = TyDyn) us -> true
  | TyRef TyDyn -> true
  | TyArray TyDyn -> true
  | TyVar (_, { contents = Some u }) -> is_ground u
  | _ -> false

(* check whether the given argument belongs to ι *)
let rec is_base_type = function
  | TyInt | TyBool | TyUnit | TyFloat | TyChar | TyString | TyDummy -> true
  | TyVar (_, { contents = Some u }) -> is_base_type u
  | _ -> false

(* u1 ~ u2 *)
let rec is_consistent u1 u2 = match u1, u2 with
  | TyVar (_, { contents = Some u1 }), u2
  | u1, TyVar (_, { contents = Some u2 }) ->
    is_consistent u1 u2
  | TyInt, TyInt | TyBool, TyBool | TyUnit, TyUnit | TyFloat, TyFloat | TyChar, TyChar | TyString, TyString | TyDummy, TyDummy -> true
  | TyVar (a1, _), TyVar (a2, _) when a1 = a2 -> true
  | TyDyn, _ | _, TyDyn -> true
  | TyFun (u11, u12), TyFun (u21, u22) ->
    (is_consistent u11 u21) && (is_consistent u12 u22)
  | TyList u1, TyList u2 -> is_consistent u1 u2
  | TyTuple us1, TyTuple us2 ->
    begin try
      List.fold_left2 (fun b u1 u2 -> b && is_consistent u1 u2) true us1 us2
    with Invalid_argument _ -> false end
  | TyRef u1, TyRef u2 -> is_consistent u1 u2
  | TyArray u1, TyArray u2 -> is_consistent u1 u2
  | _ -> false

let rec is_equal u1 u2 = match u1, u2 with
  | TyVar (_, { contents = Some u1 }), u2
  | u1, TyVar (_, { contents = Some u2 }) -> is_equal u1 u2
  | TyDyn, TyDyn
  | TyInt, TyInt
  | TyBool, TyBool
  | TyUnit, TyUnit
  | TyFloat, TyFloat
  | TyChar, TyChar
  | TyString, TyString
  | TyDummy, TyDummy
  | TyBot, TyBot -> true
  | TyVar (a1, _), TyVar (a2, _) when a1 = a2 -> true
  | TyFun (u11, u12), TyFun (u21, u22) ->
    (is_equal u11 u21) && (is_equal u12 u22)
  | TyList u1, TyList u2 -> is_equal u1 u2
  | TyTuple us1, TyTuple us2 when List.length us1 = List.length us2 ->
    List.for_all2 is_equal us1 us2
  | TyRef u1, TyRef u2 -> is_equal u1 u2
  | TyArray u1, TyArray u2 -> is_equal u1 u2
  | _ -> false

let rec is_static_type = function
  | TyDyn | TyBot -> false
  | TyVar (_, { contents = Some u }) -> is_static_type u
  | TyFun (u1, u2) -> (is_static_type u1) && (is_static_type u2)
  | TyList u -> is_static_type u
  | TyTuple us -> List.fold_left (fun b u -> b && is_static_type u) true us
  | TyRef u -> is_static_type u
  | TyArray u -> is_static_type u
  | _ -> true

let rec is_bottom_free = function
  | TyBot -> false
  | TyVar (_, { contents = Some u }) -> is_bottom_free u
  | TyFun (u1, u2) -> is_bottom_free u1 && is_bottom_free u2
  | TyList u | TyRef u | TyArray u -> is_bottom_free u
  | TyTuple us -> List.for_all is_bottom_free us
  | _ -> true

let rec dom = function
  | TyVar (_, { contents = Some u }) -> dom u
  | TyFun (u1, _) -> u1
  | TyDyn -> TyDyn
  | u -> raise @@ Destruct_undefined (Format.asprintf "failed to match: dom(%a)" Pp.pp_ty u)

let rec cod = function
  | TyVar (_, { contents = Some u }) -> cod u
  | TyFun (_, u2) -> u2
  | TyDyn -> TyDyn
  | u -> raise @@ Destruct_undefined (Format.asprintf "failed to match: cod(%a)" Pp.pp_ty u)

let rec elm = function
  | TyVar (_, { contents = Some u }) -> elm u
  | TyList u -> u
  | TyDyn -> TyDyn
  | u -> raise @@ Destruct_undefined (Format.asprintf "failed to match: elm(%a)" Pp.pp_ty u)

let rec telm n = function
  | TyVar (_, { contents = Some u }) -> telm n u
  | TyTuple us when List.length us = n -> us
  | TyDyn -> List.init n (fun _ -> TyDyn)
  | u -> raise @@ Destruct_undefined (Format.asprintf "failed to match: telm(%d, %a)" n Pp.pp_ty u)

let rec cont = function
  | TyVar (_, { contents = Some u }) -> cont u
  | TyRef u -> u
  | TyDyn -> TyDyn
  | u -> raise @@ Destruct_undefined (Format.asprintf "failed to match: cont(%a)" Pp.pp_ty u)

let rec cont_array = function
  | TyVar (_, { contents = Some u }) -> cont_array u
  | TyArray u -> u
  | TyDyn -> TyDyn
  | u -> raise @@ Destruct_undefined (Format.asprintf "failed to match: cont_array(%a)" Pp.pp_ty u)

(* meet of pointed types; [X & U] is undefined unless U is X, ? or ⊥ *)
let rec meet_pointed u1 u2 = match u1, u2 with
  | TyVar (_, { contents = Some u1 }), u2
  | u1, TyVar (_, { contents = Some u2 }) -> meet_pointed u1 u2
  | TyBot, _ | _, TyBot -> TyBot
  | TyDyn, u | u, TyDyn -> u
  | TyVar (a1, _), TyVar (a2, _) when a1 = a2 -> u1
  | TyVar _, _ | _, TyVar _ -> raise Meet_undefined
  | b1, b2 when is_base_type b1 && is_base_type b2 -> if b1 = b2 then b1 else TyBot
  | TyFun (u11, u12), TyFun (u21, u22) ->
    let u1 = meet_pointed u11 u21 in
    let u2 = meet_pointed u12 u22 in
    TyFun (u1, u2)
  | TyList u1, TyList u2 -> TyList (meet_pointed u1 u2)
  | TyTuple us1, TyTuple us2 when List.length us1 = List.length us2 ->
    TyTuple (List.map2 meet_pointed us1 us2)
  | TyRef u1, TyRef u2 -> TyRef (meet_pointed u1 u2)
  | TyArray u1, TyArray u2 -> TyArray (meet_pointed u1 u2)
  | _ -> TyBot (* different head constructors *)

(* meet of (non-pointed) types: meet_pointed whose result contains no ⊥ *)
let meet u1 u2 =
  let u = meet_pointed u1 u2 in
  if is_bottom_free u then u else raise @@ Type_utils_bug "meet contains bottom"

let fresh_tyvar =
  let counter = ref 0 in
  let body () =
    let v = !counter in
    counter := v + 1;
    TyVar (!counter, ref None)
  in body

(* for tysc *)

(* creates monomorphic typescheme *)
let tysc_of_ty u = TyScheme ([], u) 

(* When you're sure that this tyarg does not contain ν
 * you can convert it to ty *)
let tyarg_to_ty = function
  | Ty u -> u
  | TyNu -> raise @@ Type_utils_bug "failed to cast tyarg to ty"

(* for tag *)
let type_of_tag = function
  | I -> TyInt
  | B -> TyBool
  | U -> TyUnit
  | F -> TyFloat
  | C -> TyChar
  | S -> TyString
  | D -> TyDummy
  | Fn -> TyFun (TyDyn, TyDyn)
  | Li -> TyList TyDyn
  | Tp n -> TyTuple (List.init n (fun _ -> TyDyn))
  | Rf -> TyRef TyDyn
  | Ar -> TyArray TyDyn

let rec tag_of_ty = function
  | TyInt -> I
  | TyBool -> B
  | TyUnit -> U
  | TyFloat -> F
  | TyChar -> C
  | TyString -> S
  | TyDummy -> D
  | TyFun (TyDyn, TyDyn) -> Fn
  | TyList TyDyn -> Li
  | TyTuple us ->
    if List.fold_left (fun b u -> b && u = TyDyn) true us then Tp (List.length us) else assert false
  | TyRef TyDyn -> Rf
  | TyArray TyDyn -> Ar
  | TyVar (_, {contents = Some u}) -> tag_of_ty u
  | _ -> assert false
