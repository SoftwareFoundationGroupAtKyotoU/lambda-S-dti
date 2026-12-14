let get = fun r -> !r in
let set = fun r -> fun v -> r := v in
let r = (ref 1 : ?) in
set r (get r + 1 : ?);
let x = (get r : int) in
let s = (ref (1, true) : ?) in
let (a, b) = (get s : (int * ?)) in
print_int (x + a);;
