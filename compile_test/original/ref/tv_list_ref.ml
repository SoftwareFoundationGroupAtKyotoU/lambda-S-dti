let f = fun (u: unit) -> (ref [] : ?) in
let r = f () in
let r1 = (r : (? list) ref) in
r1 := (1 : ?) :: !r1;
let r2 = (r : (int list) ref) in
match !r2 with x :: _ -> print_int x | [] -> print_int 0;;
