open Syntax

exception Type_utils_bug of string

(** Raised by [meet_pointed] when the meet is undefined. *)
exception Meet_undefined

(** Raised by [dom], [cod], [elm], [telm], [cont] and [cont_array] when the
    type has another shape. *)
exception Destruct_undefined of string

val is_base_type : ty -> bool

val is_static_type : ty -> bool

val is_ground : ty -> bool

val is_equal : ty -> ty -> bool

val is_consistent : ty -> ty -> bool

val is_bottom_free : ty -> bool

val dom : ty -> ty

val cod : ty -> ty

val elm : ty -> ty

val telm : int -> ty -> ty list

val cont : ty -> ty

val cont_array : ty -> ty

(** Meet of pointed types (partial function, raises Meet_undefined) *)
val meet_pointed : ty -> ty -> ty

(** Meet of types: [meet_pointed] whose result contains no ⊥ *)
val meet : ty -> ty -> ty

(** Returns a fresh type variable. *)
val fresh_tyvar : unit -> ty

val tyarg_to_ty : Syntax.tyarg -> ty

val tysc_of_ty : ty -> tysc

val tag_of_ty : ty -> tag

val type_of_tag : tag -> ty