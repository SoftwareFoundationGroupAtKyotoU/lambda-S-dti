let f = fun (u: unit) -> (ref ((fun y -> y), (fun z -> z)) : ?) in
let r = f () in
let r1 = (r : ((? -> ?) * ?) ref) in
let (g, h) = !r1 in
let b = ((g (3 : ?)) : int) in
let r2 = (r : ((int -> int) * ?) ref) in
let (g2, _) = !r2 in
r1 := ((fun x -> x), (fun (w: ?) -> w));
print_int (b + g2 4);;
