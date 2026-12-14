let f = fun (u: unit) -> (Array.make 1 ((fun y -> y), 0) : ?) in
let a = f () in
let a1 = (a : (? * int) array) in
let (g, k) = a1.(0) in
let a2 = (a : ((bool -> bool) * ?) array) in
a2.(0) <- ((fun b -> b), (5 : ?));
let (g2, k2) = a1.(0) in
print_int (k + (k2 : int));;
