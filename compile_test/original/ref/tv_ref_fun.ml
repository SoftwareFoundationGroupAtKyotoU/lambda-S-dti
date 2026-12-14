let f = fun (u: unit) -> (ref (fun y -> y) : ?) in
let r = f () in
let r2 = (r : (? -> ?) ref) in
let g = !r2 in
let a = ((g (1 : ?)) : int) in
let r3 = (r : (int -> int) ref) in
r3 := (fun x -> x + 10);
print_int (a + (!r2 (2 : ?) : int));;
