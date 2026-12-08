open Syntax
open Type_utils
open Format
open Ftv
open Pp

exception Unify_error of string

let rec unify = function
  (* CConsistent (U, U) *)
  (* When tyvar is already instantiated *)
  | CConsistent (TyVar (_, { contents = Some u1 }), u2)
  | CConsistent (u1, TyVar (_, { contents = Some u2 })) ->
    unify @@ CConsistent (u1, u2)
  (* iota ~ iota *)
  | CConsistent (u1, u2) when u1 = u2 && is_base_type u1 -> ()
  (* X ~ X *)
  | CConsistent (TyVar (a1, {contents = None}), TyVar (a2, {contents = None})) when a1 = a2 -> ()
  (* ? ~ U or U ~ ? *)
  | CConsistent (TyDyn, _) | CConsistent (_, TyDyn) -> ()
  (* U11->U12 ~ U21->U22 *)
  | CConsistent (TyFun (u11, u12), TyFun (u21, u22)) ->
    unify @@ CConsistent (u11, u21);
    unify @@ CConsistent (u12, u22)
  (* U1->U2 ~ X or X ~ U1->U2 *)
  | CConsistent (TyFun (u1, u2), TyVar x) | CConsistent (TyVar x, TyFun (u1, u2)) as c ->
    if TV.mem x (ftv_ty (TyFun (u1, u2))) then raise @@ Unify_error (asprintf "cannot solve a constraint because of occurance: %a" pp_constr c)
    else let x1, x2 = fresh_tyvar (), fresh_tyvar () in
    unify @@ CEqual (TyVar x, TyFun (x1, x2));
    unify @@ CConsistent (x1, u1);
    unify @@ CConsistent (x2, u2)
  (* U1 list ~ U2 list *)
  | CConsistent (TyList u1, TyList u2) -> 
    unify @@ CConsistent (u1, u2)
  (* U list ~ X or X ~ U list *)
  | CConsistent (TyList u, TyVar x) | CConsistent (TyVar x, TyList u) as c ->
    if TV.mem x (ftv_ty (TyList u)) then raise @@ Unify_error (asprintf "cannot solve a constraint because of occurance: %a" pp_constr c)
    else let y = fresh_tyvar () in
    unify @@ CEqual (TyVar x, TyList y);
    unify @@ CConsistent (y, u)
  (* (U11,...,U1n) ~ (U21,...,U2m) *)
  | CConsistent (TyTuple us1, TyTuple us2) as c ->
    begin try 
      List.iter2 (fun u1 u2 -> unify @@ CConsistent (u1, u2)) us1 us2
    with
      Invalid_argument _ -> raise @@ Unify_error (asprintf "cannot solve a constraint because of the difference of the tuple length: %a" pp_constr c)
    end
  (* (U1,...,Un) ~ X or X ~ (U1,...,Un) *)
  | CConsistent (TyTuple us, TyVar x) | CConsistent (TyVar x, TyTuple us) as c ->
    if TV.mem x (ftv_ty (TyTuple us)) then raise @@ Unify_error (asprintf "cannot solve a constraint because of occurance: %a" pp_constr c)
    else 
      let ys = List.map (fun _ -> fresh_tyvar ()) us in
      unify @@ CEqual (TyVar x, TyTuple ys);
      List.iter2 (fun y u -> unify @@ CConsistent (y, u)) ys us
  (* U1 ref ~ U2 ref *)
  | CConsistent (TyRef u1, TyRef u2) -> 
    unify @@ CConsistent (u1, u2)
  (* U ref ~ X or X ~ U ref *)
  | CConsistent (TyRef u, TyVar x) | CConsistent (TyVar x, TyRef u) as c ->
    if TV.mem x (ftv_ty (TyRef u)) then raise @@ Unify_error (asprintf "cannot solve a constraint because of occurance: %a" pp_constr c)
    else let y = fresh_tyvar () in
    unify @@ CEqual (TyVar x, TyRef y);
    unify @@ CConsistent (y, u)
  (* U1 array ~ U2 array *)
  | CConsistent (TyArray u1, TyArray u2) -> 
    unify @@ CConsistent (u1, u2)
  (* U array ~ X or X ~ U array *)
  | CConsistent (TyArray u, TyVar x) | CConsistent (TyVar x, TyArray u) as c ->
    if TV.mem x (ftv_ty (TyArray u)) then raise @@ Unify_error (asprintf "cannot solve a constraint because of occurance: %a" pp_constr c)
    else let y = fresh_tyvar () in
    unify @@ CEqual (TyVar x, TyArray y);
    unify @@ CConsistent (y, u)
  (* U ~ X or X ~ U *)
  | CConsistent (u, TyVar x) | CConsistent (TyVar x, u) ->
    unify @@ CEqual (TyVar x, u)
  (* CEqual (T, T) *)
  (* When tyvar is already instantiated *)
  | CEqual (TyVar (_, { contents = Some u1 }), u2)
  | CEqual (u1, TyVar (_, { contents = Some u2 })) ->
    unify @@ CEqual (u1, u2)
  (* CEqual can be used only for static types *)
  | CEqual (u1, u2) as c when not (is_static_type u1 && is_static_type u2) ->
    raise @@ Unify_error (asprintf "invalid constraint: %a" pp_constr c)
  (* ioType_bugta = iota *)
  | CEqual (TyInt, TyInt) | CEqual (TyBool, TyBool) | CEqual (TyUnit, TyUnit) | CEqual (TyFloat, TyFloat) | CEqual (TyChar, TyChar) | CEqual (TyString, TyString) | CEqual (TyDummy, TyDummy) (*when t1 = t2 && is_base_type t1 *) -> ()
  (* X = X *)
  | CEqual (TyVar (a1, _), TyVar (a2, _)) when a1 = a2 -> ()
  (* T11->T12 = T21->T22 *)
  | CEqual (TyFun (t11, t12), TyFun (t21, t22)) ->
    unify @@ CEqual (t11, t21);
    unify @@ CEqual (t12, t22)
  (* T1 list = T2 list *)
  | CEqual (TyList t1, TyList t2) ->
    unify @@ CEqual (t1, t2)
  (* (U11,...,U1n) = (U21,...,U2n) *)
  | CEqual (TyTuple ts1, TyTuple ts2) as c ->
    begin try 
      List.iter2 (fun t1 t2 -> unify @@ CEqual (t1, t2)) ts1 ts2
    with
      Invalid_argument _ -> raise @@ Unify_error (asprintf "cannot solve a constraint because of the difference of the tuple length: %a" pp_constr c)
    end
  (* T1 ref = T2 ref *)
  | CEqual (TyRef t1, TyRef t2) ->
    unify @@ CEqual (t1, t2)
  (* T1 array = T2 array *)
  | CEqual (TyArray t1, TyArray t2) ->
    unify @@ CEqual (t1, t2)
  (* T = X or X = T *)
  | CEqual (t, TyVar (_, tref as tv)) (*when not (is_tyvar t)*) | CEqual (TyVar (_, tref as tv), t) as c ->
    if TV.mem tv (ftv_ty t) then raise @@ Unify_error (asprintf "cannot solve a constraint because of occurance: %a" pp_constr c)
    (* else if not @@ is_static_type t then raise @@ Unify_error "unify: constraint is ill-formed" *)
    else tref := Some t
  | _ as c ->
    raise @@ Unify_error (asprintf "cannot solve a constraint: %a" pp_constr c)

let destruct f u = try f u with Destruct_undefined msg -> raise @@ Unify_error msg

let rec unify_dom = function
  | TyVar (_, { contents = Some u }) -> unify_dom u
  | TyVar (_, ({ contents = None } as tv)) ->
    let u1, u2 = fresh_tyvar (), fresh_tyvar () in
    tv := Some (TyFun (u1, u2));
    u1
  | u -> destruct dom u

let rec unify_cod = function
  | TyVar (_, { contents = Some u }) -> unify_cod u
  | TyVar (_, ({ contents = None } as tv)) ->
    let u1, u2 = fresh_tyvar (), fresh_tyvar () in
    tv := Some (TyFun (u1, u2));
    u2
  | u -> destruct cod u

let rec unify_lelm = function
  | TyVar (_, { contents = Some u }) -> unify_lelm u
  | TyVar (_, ({ contents = None } as tv)) ->
    let u = fresh_tyvar () in
    tv := Some (TyList u);
    u
  | u -> destruct elm u

let rec unify_telm n = function
  | TyVar (_, { contents = Some u }) -> unify_telm n u
  | TyVar (_, ({ contents = None } as tv)) ->
    let us = List.init n (fun _ -> fresh_tyvar ()) in
    tv := Some (TyTuple us);
    us
  | u -> destruct (telm n) u

let rec unify_cont = function
  | TyVar (_, { contents = Some u }) -> unify_cont u
  | TyVar (_, ({ contents = None } as tv)) ->
    let u = fresh_tyvar () in
    tv := Some (TyRef u);
    u
  | u -> destruct cont u

let rec unify_cont_array = function
  | TyVar (_, { contents = Some u }) -> unify_cont_array u
  | TyVar (_, ({ contents = None } as tv)) ->
    let u = fresh_tyvar () in
    tv := Some (TyArray u);
    u
  | u -> destruct cont_array u

(* === pointed types === *)

(* ST(U⊥): replace every ? and ⊥ by a distinct fresh type variable *)
let rec staticize = function
  | TyVar (_, { contents = Some u }) -> staticize u
  | TyDyn | TyBot -> fresh_tyvar ()
  | TyFun (u1, u2) -> TyFun (staticize u1, staticize u2)
  | TyList u -> TyList (staticize u)
  | TyTuple us -> TyTuple (List.map staticize us)
  | TyRef u -> TyRef (staticize u)
  | TyArray u -> TyArray (staticize u)
  | u -> u

let rec unify_meet_pointed u1 u2 = match u1, u2 with
  | TyVar (_, { contents = Some u1 }), u2
  | u1, TyVar (_, { contents = Some u2 }) ->
    unify_meet_pointed u1 u2
  | TyInt, TyInt -> TyInt
  | TyBool, TyBool -> TyBool
  | TyUnit, TyUnit -> TyUnit
  | TyFloat, TyFloat -> TyFloat
  | TyChar, TyChar -> TyChar
  | TyString, TyString -> TyString
  | TyDummy, TyDummy -> TyDummy
  | TyBot, _ | _, TyBot -> TyBot
  | TyDyn, u | u, TyDyn -> u
  | TyVar (a1, _), TyVar (a2, _) when a1 = a2 -> u1
  | TyVar (_, tref as tv), u | u, TyVar (_, tref as tv) ->
    if TV.mem tv (ftv_ty u) then begin
      tref := Some TyDummy;
      TyBot
    end else begin
      let u' = staticize u in
      tref := Some u';
      unify_meet_pointed u' u
    end
  | TyFun (u11, u12), TyFun (u21, u22) ->
    let u1 = unify_meet_pointed u11 u21 in
    let u2 = unify_meet_pointed u12 u22 in
    TyFun (u1, u2)
  | TyList u1, TyList u2 ->
    TyList (unify_meet_pointed u1 u2)
  | TyTuple us1, TyTuple us2 when List.length us1 = List.length us2 ->
    TyTuple (List.map2 unify_meet_pointed us1 us2)
  | TyRef u1, TyRef u2 -> TyRef (unify_meet_pointed u1 u2)
  | TyArray u1, TyArray u2 -> TyArray (unify_meet_pointed u1 u2)
  | _ -> TyBot (* different head constructors *)

(* unify_meet_pointed whose result must contain no ⊥ *)
let unify_meet u1 u2 =
  let u = unify_meet_pointed u1 u2 in
  if is_bottom_free u then u
  else raise @@ Unify_error (asprintf "meet contains bottom: %a & %a" pp_ty u1 pp_ty u2)
