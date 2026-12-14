let f = fun (u: unit) -> (ref (ref (fun y -> y)) : ?) in
let r = f () in
let r1 = (r : (? ref) ref) in
let inner = !r1 in
let r2 = (r : ((int -> int) ref) ref) in
let inner2 = !r2 in
inner2 := (fun x -> x + 3);
print_int (((!inner) : int -> int) 1);;
