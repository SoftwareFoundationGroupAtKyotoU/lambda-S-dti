let f = fun (u:unit) -> ref (1 : ?) in
let g = ((f : ?) : unit -> int ref) in
let h = ((g : ?) : unit -> bool ref) in (* the middle of the result coercion is int & bool = ⊥, but h is never called *)
print_int 0;;
