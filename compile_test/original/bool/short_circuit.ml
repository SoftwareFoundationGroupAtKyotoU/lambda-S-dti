let t = (false && (print_int 1; true)) || (true || (print_int 2; false)) in
let u = false && (((true : ?) : int) = 0) in
let v = true || (((true : ?) : int) = 0) in
print_bool t; print_bool u; print_bool v;;
