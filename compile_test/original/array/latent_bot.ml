let f = fun (u:unit) -> Array.make 1 (1 : ?) in
let g = ((f : ?) : unit -> int array) in
let h = ((g : ?) : unit -> bool array) in (* the middle of the result coercion is int & bool = ⊥, but h is never called *)
print_int 0;;
