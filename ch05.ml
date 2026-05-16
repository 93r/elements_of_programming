open Ch03

let abs a =
	if a < Int.zero
	then -a
	else a

let slow_remainder a b =
	let a = ref a in
	while b <= !a do
	  a := !a - b
	done;
	!a

let slow_quotient a b =
	let n = ref Int.zero in
	let a = ref a in
	while b <= !a do
	  a := !a - b;
	  n := Int.succ !n (* or: incr n *)
	done;
	!n

let rec remainder_recursive a b =
	(* Precondition: a >= b > 0 *)
	let a = ref a in
	let exception A_le_B in
	try
	if !a - b >= b
	then
	  begin
	    a := remainder_recursive !a (b + b);
	    if !a < b then raise A_le_B
	  end;
	!a - b
	with
	  A_le_B -> !a

let remainder_nonnegative a b =
	(* Precondition: a >= 0 && b > 0 *)
	if a < b
	then a
	else remainder_recursive a b

let half x = x / 2

let largest_doubling a b =
	(* Precodition: a >= b > 0 *)
	let b = ref b in
	while !b <= a - !b do
	  b := !b + !b
	done;
	!b

let remainder_nonnegative_iterative a b =
	(* Precondition: a >= 0 && b > 0 *)
	let c = ref (largest_doubling a b) in
	let a = ref a in
	let exception A_le_B in
	try
	  a := !a - !c;
	  while !c <> b do
	    c := half !c;
	    if !c <= !a
	    then a := !a - !c
	  done;
	  !a
	with
	  A_le_B -> !a

let subtractive_gcd_nonzero a b =
	(* Precondition: a > 0 && b > 0 *)
	let a = ref a in
	let b = ref b in
	(* version based on the book
	try
	while true do
	  if !b < !a then a := !a - !b
	  else if !a < !b then b := !b - !a
	  else raise Exit
	done;
	assert false
	with Exit -> !a
	*)
	while !a <> !b do
	  if !b < !a then a := !a - !b
	  else if !a < !b then b := !b - !a
	done;
	!a

module type EuclideanMonoid = sig
	type t
	val zero : t
	val sub : t -> t -> t
end

module Gcd = functor (T : EuclideanMonoid) -> struct
	type t = T.t
	let subtractive_gcd a b =
	  assert (a >= T.zero && b >= T.zero && not (a = T.zero && b = T.zero));
	  let a = ref a in
	  let b = ref b in
	  let exception Ret_a in
	  let exception Ret_b in
	  try
	  while true do
	    if !b = T.zero then raise Ret_a;
	    while !b <= !a do a := T.sub !a !b done;
	    if !a = T.zero then raise Ret_b;
	    while !a <= !b do b := T.sub !b !a done
	  done;
	  assert false
	  with
	    | Ret_a -> !a
	    | Ret_b -> !b
end

module Gcd_int = Gcd (Int)

let fast_subtractive_gcd a b =
	(* Precondition: a >= 0 & b >= 0 && not (a = 0 && b = 0) *)
	let a = ref a in
	let b = ref b in
	let exception Ret_a in
	let exception Ret_b in
	try
	while true do
	  if !b = Int.zero then raise Ret_a;
	  a := remainder_nonnegative !a !b;
	  if !a = Int.zero then raise Ret_b;
	  b := remainder_nonnegative !b !a
	done;
	assert false
	with
	  | Ret_a -> !a
	  | Ret_b -> !b

let gcd a b =
	let a = ref a in
	let b = ref b in
	let exception Ret_a in
	let exception Ret_b in
	try
	while true do
	  if !b = Int.zero then raise Ret_a;
	  a := !a mod !b;
	  if !a = Int.zero then raise Ret_b;
	  b := !b mod !a
	done; assert false
	with
	  | Ret_a -> !a
	  | Ret_b -> !b

let rec quotient_remainder_nonnegative a b =
	(* Precondition: a >= 0 && b > 0 *)
	let a = ref a in
	if !a < b then (Int.zero,!a)
	else if !a - b < b then (Int.one,!a - b)
	else begin
	  let q = quotient_remainder_nonnegative !a (b + b) in
	  let m = twice (fst q) in
	  a := snd q;
	  if !a < b then (m,!a)
	  else (succ m,!a - b)
	end

let rec quotient_remainder_nonnegative_iterative a b =
	(* Precondition: a >= 0 && b > 0 *)
	let a = ref a in
	if !a < b then (Int.zero,!a)
	else begin
	  let c = ref (largest_doubling !a b) in
	  let n = ref Int.one in
	  a := !a - !c;
	  while !c <> b do
	    n := twice !n;
	    c := half !c;
	    if !c <= !a
	    then begin
	      a := !a - !c;
	      incr n
	    end
	  done;
	  (!n,!a)
	end

let remainder a b remnd =
	(* Precondition: b <> 0 *)
	let r = ref Int.zero in 
	(* r := -(remnd a (-b)); *)
	if a < Int.zero
	then
	  if b < Int.zero
	  then r := -(remnd (-a) (-b))
	  else begin
	    r := (remnd (-a) (-b));
	    if !r <> Int.zero then r := b - !r
	  end
	else
	  if b < Int.zero
	  then begin
	    r := (remnd a (-b));
	    if !r <> Int.zero then r := b + !r
	  end
	  else r := (remnd a b)
	;
	!r

let quotient_remainder a b quo_rem =
	(* Precondition: b <> 0 *)
	let q_r = ref (Int.zero,Int.zero) in
	if a < Int.zero
	then
	  if b < Int.zero
	  then begin
	    q_r := quo_rem (-a) (-b);
	    q_r := (fst !q_r,-snd !q_r)
	  end
	  else begin
	    q_r := quo_rem (-a) b;
	    if snd !q_r <> Int.zero
	    then q_r := (Int.succ (fst !q_r),b-snd !q_r);
	    q_r := (-fst !q_r,snd !q_r)
	  end
	else
	  if b < Int.zero
	  then begin
	    q_r := quo_rem a (-b);
	    if snd !q_r <> Int.zero
	    then q_r := (Int.succ (fst !q_r),b+snd !q_r);
	    q_r := (-fst !q_r,snd !q_r)
	  end
	  else q_r := quo_rem a b
	;
	!q_r

