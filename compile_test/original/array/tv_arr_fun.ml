let f = fun (u: unit) -> (Array.make 2 (fun y -> y) : ?) in
let a = f () in
let a1 = (a : (? -> ?) array) in
let g = a1.(0) in
let n = ((g (7 : ?)) : int) in
let a2 = (a : (int -> int) array) in
a2.(1) <- (fun x -> x + 1);
print_int (n + (a1.(1) (1 : ?) : int));;
