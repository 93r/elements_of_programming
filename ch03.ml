let rec power_left_associated a n op =
	(* Precondition: n > 0 *)
	if n = Int.one
	then a
	else op (power_left_associated a (n - Int.one) op) a

let rec power_right_associated a n op =
	(* Precondition: n > 0 *)
	if n = Int.one
	then a
	else op a (power_right_associated a (n - Int.one) op)

let rec power_0 a n op =
	(* Precondition: associative(op) && n > 0 *)
	let int_two = Int.one + Int.one in
	if n = Int.one
	then a
	else
	  if n mod int_two = Int.zero
	  then power_0 (op a a) (n/int_two) op
	  else op (power_0 (op a a) (n/int_two) op) a

let rec power_1 a n op =
	(* Precondition: associative(op) && n > 0 *)
	let int_two = Int.one + Int.one in
	if n = Int.one
	then a
	else
	  let r = power_1 (op a a) (n/int_two) op in
	  if n mod int_two <> Int.zero
	  then op r a
	  else r

let rec power_accumulate_0 r a n op =
	(* Precondition: associative(op) && n >= 0 *)
	let int_two = Int.one + Int.one in
	if n = Int.zero
	then r
	else
	  if n mod int_two <> Int.zero
	  then op r a
	  else power_accumulate_0 r (op a a) (n/int_two) op

let rec power_accumulate_1 r a n op =
	(* Precondition: associative(op) && n >= 0 *)
	let int_two = Int.one + Int.one in
	if n = Int.zero
	then r
	else
	  if n = Int.one
	  then op r a
	  else
	    if n mod int_two <> Int.zero
	    then op r a
	    else power_accumulate_1 r (op a a) (n/int_two) op

let rec power_accumulate_2 r a n op =
	(* Precondition: associative(op) && n >= 0 *)
	let int_two = Int.one + Int.one in
	if n = Int.zero
	then r
	else
	  if n mod int_two <> Int.zero && n = Int.one
	  then op r a
	  else
	    power_accumulate_2
	     (if n mod int_two <> Int.zero then (op r a) else r)
	     (op a a)
	     (n/int_two)
	     op

(* compare this with power_accumulate_2 *)
let rec power_accumulate_2_lazy r a n op =
	(* Precondition: associative(op) && n >= 0 *)
	let int_two = Int.one + Int.one in
	let r0 = lazy (op r a) in
	if n = Int.zero
	then r
	else
	  if n mod int_two <> Int.zero && n = Int.one
	  then Lazy.force r0
	  else
	    power_accumulate_2_lazy
	     (if n mod int_two <> Int.zero then Lazy.force r0 else r)
	     (op a a)
	     (n/int_two)
	     op

let rec power_accumulate_3 r a n op =
	(* Precondition: associative(op) && n >= 0 *)
	let int_two = Int.one + Int.one in
	let r = ref r in
	let ret = ref !r in
	if n mod int_two <> Int.zero
	then begin
	  r := op !r a;
	  if n = Int.one then ret := !r
	end
	else
	  if n = Int.zero
	  then ret := !r
	  else begin
	    let a = op a a in
	    let n = n / int_two in
	    r := power_accumulate_3 !r a n op
	  end
	; !r

let power_accumulate_4 r a n op =
	(* Precondition: associative(op) && n >= 0 *)
	let int_two = Int.one + Int.one in
	let r = ref r in
	let a = ref a in
	let n = ref n in
	try
	while true do
	 if !n mod int_two <> Int.zero
	 then begin
	   r := op !r !a;
	   if !n = Int.one then raise Exit
	 end
	 else if !n = Int.zero
	   then raise Exit
	   else begin
	     a := op !a !a;
	     n := !n / int_two
	   end
	done ; assert false
	with Exit -> !r

let power_accumulate_positive_0 r a n op =
	(* Precondition: associative(op) && n > 0 *)
	let int_two = Int.one + Int.one in
	let r = ref r in
	let a = ref a in
	let n = ref n in
	try
	while true do
	 if !n mod int_two <> Int.zero
	 then begin
	   r := op !r !a;
	   if !n = Int.one then raise Exit
	 end
	 else begin
	   a := op !a !a;
	   n := !n / int_two
	 end
	done ; assert false
	with Exit -> !r

let power_accumulate_5 r a n op =
	(* Precondition: associative(op) && n >= 0 *)
	if n = Int.zero
	then r
	else power_accumulate_positive_0 r a n op

let power_2 a n op =
	(* Precondition: associative(op) && n > 0 *)
	power_accumulate_5 a a (n - Int.one) op

let power_3 a n op =
	(* Precondition: associative(op) && n > 0 *)
	let int_two = Int.one + Int.one in
	let a = ref a in
	let n = ref n in
	while !n mod int_two = Int.zero do
	  a := op !a !a;
	  n := !n / int_two
	done;
	n := !n / int_two;
	if !n = Int.zero
	then !a
	else power_accumulate_positive_0 !a (op !a !a) !n op

(* Ex 3.2 -{ *)
let successor n = n + 1
let predecessor n = n - 1
let twice n = n + n
let half_nonnegative n = n / 2
let binary_scale_down_nonnegative n k =
	let two_power_k = int_of_float (2. ** (float_of_int k)) in
	n / two_power_k

let binary_scale_up_nonnegative n k =
	let two_power_k = int_of_float (2. ** (float_of_int k)) in
	two_power_k * n

let positive n = n > 0
let negative n = n < 0
let zero n = n = 0
let one n = n = 1
let even n = n mod 2 = 0
let odd n = not (even n)
(* Ex 3.2 -} *)

let power_accumulate_positive r a n op =
	(* Precondition: associative(op) && positive(n) *)
	let r = ref r in
	let a = ref a in
	let n = ref n in
	try
	while true do
	  if odd !n
	  then begin
	    r := op !r !a;
	    raise Exit
	  end;
	  a := op !a !a;
	  n := half_nonnegative !n
	done;
	assert false
	with
	  | Exit -> !r

let power_accumulate r a n op =
	(* Precondition: associative(op) && not negative(op) *)
	if zero n
	then r
	else power_accumulate_positive r a n op

let power a n op =
	(* Precondition: associative(op) && positive(n) *)
	let a = ref a in
	let n = ref n in
	while even !n do
	  a := op !a !a;
	  n := half_nonnegative !n
	done;
	n := half_nonnegative !n;
	if zero !n
	then !a
	else power_accumulate_positive !a (op !a !a) !n op

let power_with_id a n op id =
	(* Precondition: associative(op) && not negative(n) *)
	if zero n
	then id
	else power a n op

let fibonacci_matrix_multiply (x_m0,x_m1) (y_m0,y_m1) =
	(
	x_m0 * (y_m1 + y_m0) + x_m1 * y_m0,
	x_m0 * y_m0 + x_m1 * y_m1
	)

let fibonacci n =
	(* Precondition: n >= 0 *)
	if n = Int.zero
	then Int.zero
	else fst (power (Int.one,Int.zero) n fibonacci_matrix_multiply)

