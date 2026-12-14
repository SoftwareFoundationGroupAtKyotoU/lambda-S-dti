let f = fun (u: unit) -> (ref (fun y -> y) : ?) in
let id = fun x -> x in
let r = f () in
let p = fun (rr: ?) -> let q = (rr : (? -> ?) ref) in id q in
let q1 = p r in
let q2 = p r in
q1 := (fun (x: ?) -> x);
print_int (((!q2) (8 : ?)) : int);;
