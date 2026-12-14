let swap = fun r -> fun (v: ?) -> let old = !r in r := v; old in
let mk = fun (u: unit) -> (ref (fun y -> y) : ?) in
let r = (mk () : ? ref) in
let old = swap r (fun (x: int) -> x * 2) in
let h = ((!r) : int -> int) in
print_int (h 5 + ((old : int -> int) 1));;
