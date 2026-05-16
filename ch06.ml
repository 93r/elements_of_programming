(* myint.ml *)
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
(* myint.ml - end *)

module type Readable = sig
	type t
	type value_t
	val source : t -> value_t
end

module type Iterator = sig
	type t
	type value_t
	type distance_t
	val pred : t -> t
	val succ : t -> t
	val source : t -> value_t
	val compare : t -> t -> int
end

let increment x =
	(* Precondition: successor x is defined *)
	x := successor !x

let add f n =
	(* Precondition: n >= 0 && weak_range f n *)
	let f = ref f in
	let n = ref n in
	while not (zero !n) do
	  n := predecessor !n;
	  f := successor !f
	done;
	!f

let sub f l =
	(* Precondition: bounded_range f l *)
	let n = ref 0 in
	let f = ref f in
	while !f <> l do
	  n := successor !n;
	  f := successor !f
	done;
	!n

let source f = !f

let for_each f l proc =
	(* Precondition: readable_bounded_range f l *)
	let f = ref f in
	while !f <> l do
	  proc (source f);
	  f := successor !f
	done;
	proc

let find f l x =
	(* Precondition: readable_bounded_range f l *)
	let f = ref f in
	while !f <> l && (source f) <> x do
	  f := successor !f
	done;
	!f

let find_if f l p =
	(* Precondition: readable_bounded_range f l *)
	let f = ref f in
	while !f <> l && not (p !f) do
	  f := successor !f
	done;
	!f

(* Ex. 6.1 -- *)
let find_if_not f l p =
	(* Precondition: readable_bounded_range f l *)
	let f = ref f in
	while !f <> l && p !f do
	  f := successor !f
	done;
	!f

(* TODO: Check the (* or: ... *) comment! *)
let all f l p =
	l = find_if_not f l p (* or: l <> find_if f l p *)

let none f l p =
	l = find_if f l p (* or: l <> find_if_not f l p *)

let not_all f l p =
	l <> find_if_not f l p (* or: l = find_if f l p *)

let some f l p =
	l <> find_if f l p (* or: l = find_if_not f l p *)
let any = some
(* Ex. 6.1 - end *)

let count_if f l p j =
	(* Precondition: readable_bounded_range f l *)
	let f = ref f in
	let j = ref j in
	while !f <> l do
	  if (p !f) then j := successor !j;
	  f := successor !f
	done;
	!j

(* Ex. 6.2 *)
(**
let count_if_via_for_each f l p =
	let n = ref 0 in
	let f_obj = function
	  | `Get_value -> !n
	  | `Count_if x -> if p x then (incr n; !n) else !n
	in
	ignore (for_each f l (fun x -> f_obj (`Count_if x)));
	f_obj `Get_value
	*)
(* Ex. 6.2 - end *)

let count_if_distance_0 f l p =
	(* Precondition: readable_bounded_range f l *)
	count_if f l p 0

let reduce_nonempty f l op func =
	(* Precondition: bounded_range f l && f <> l *)
	(* Precondition: partially_associative op *)
	(* Precondition: (all x) of inc f,exc l func x is defined *)
	let f = ref f in
	let r = ref (func !f) in
	while !f <> l do
	  r := (op !r (func !f));
	  f := successor !f
	done;
	!r

let reduce f l op func z =
	(* Precondition: bounded_range f l *)
	(* Precondition: partially_associative op *)
	(* Precondition: (all x) of incf,exc l func x is defined *)
	if f = l then z
	else reduce_nonempty f l op func

let do_while f p = f (); while p () do f() done

let reduce_nonzeroes f l op func z =
	(* Precondition: bounded_range f l *)
	(* Precondition: partially_associative op *)
	(* Precondition: (all x) of incf,exc l func x is defined *)
	let exception Ret_z in
	let f = ref f in
	try
	let x = ref (func !f) in
	do_while
	  (fun () ->
	    if !f == l then raise Ret_z;
	    f := successor !f
	  )
	  (fun () ->
	    if !x = z
	    then (x := func !f; true)
	    else false
	  );
	while !f <> l do
	  let y = func !f in
	  if y <> z then x := op !x y;
	  f := successor !f
	done;
	!x
	with
	  | Ret_z -> z

let for_each_n f n proc =
	(* Precondition: readable_weak_range f n *)
	let f = ref f in
	let n = ref n in
	while not (zero !n) do
	  n := predecessor !n;
	  proc (source f);
	  f := successor !f
	done;
	(proc,!f)

let find_n f n x =
	(* Precondition: readable_weak_range f n *)
	let f = ref f in
	let n = ref n in
	while not (zero !n) && (source f) <> x do
	  n := predecessor !n;
	  f := successor !f
	done;
	(!f,!n)

(* Ex. 6.3 -- *)

let find_if_unguarded f p =
	(* Precondtion: (any l) readable_bounded_range f l && some f l p *)
	let f = ref f in
	while not (p (source f)) do f := source f done;
	!f
	(* Postcondition: p (source v) *)

let find_mismatch f0 l0 f1 l1 r =
	(* Precondition: readable_bounded_range f0 l0 *)
	(* Precondition: readable_bounded_range f1 l1 *)
	let f0 = ref f0 in
	let f1 = ref f1 in
	while !f0 <> l0 && !f1 <> l1 && (r (source f0) (source f1)) do
	  f0 := successor !f0;
	  f1 := successor !f1
	done;
	(!f0,!f1)

(* Ex. 6.4 -- *)
(* Ex. 6.5 -- *)

let find_adjacent_mismatch f l r =
	(* Precondition: readable_bounded_range f l *)
	if f = l
	then l
	else begin
	  let f = ref f in
	  let x = ref (source f) in
	  f := successor !f;
	  while !f <> l && (r !x (source f)) do
	    x := source f;
	    f := successor !f
	  done;
	  !f
	end

let relation_preserving f l r =
	(* Precondition: readable_bounded_range f l *)
	l = find_adjacent_mismatch f l r

let strictly_increasing_range f l r =
	(* Precondition: readable_bounded_range f l && weak_ordering r *)
	relation_preserving f l r

let complement_of_converse r = fun a b -> not (r b a)

let increasing_range f l r =
	(* Precondition: readable_bounded_range f l && weak_ordering r *)
	relation_preserving f l (complement_of_converse r)

let partioned f l p =
	(* Precondition: readable_bounded_range f l *)
	l = find_if_not (find_if f l p) l p

(* Ex. 6.6 *)

let find_adjacent_mismatch_forward f l r =
	(* Precondition: readable_bounded_range f l *)
	if f = l
	then l
	else begin
	  let t = ref f in
	  let f = ref f in
	  do_while
	    (fun () -> f := successor !f)
	    (fun () ->
	      if !f <> l && r (source t) (source f)
	      then (t := !f; true)
	      else false);
	  !f
	end

let partition_point_n f n p =
	(* Precondition: readable_counted_range f n && partitioned_n f n p *)
	let f = ref f in
	let n = ref n in
	while not (zero !n) do
	  let h = ref (half_nonnegative !n) in
	  let m = ref (!f + !h) in
	  if p (source m)
	  then n := !h
	  else begin
	    n := !n - (successor !h);
	    f := successor !m
	  end
	done;
	!f

let partition_point f l p =
	(* Precondition: readable_bounded_range f l && partitioned f l p *)
	partition_point_n f (l - f) p

let lower_bound_predicate a r = fun x -> not (r x a)

let lower_bound_n f n a r =
	(* Precondition: weak_ordering r && increasing_counted_range f n r *)
	let p = lower_bound_predicate a r in
	partition_point_n f n p

let upper_bound_predicate a r = fun x : bool -> (r a x)

let upper_bound_n f n a r =
	(* Precondition: weak_ordering r && increasing_counted_range f n r *)
	let p = upper_bound_predicate a r in
	partition_point_n f n p

(* Ex. 6.7 *)

let operator_minus l n = 
	(* Precondition: n >= 0 && (exists f in l) weak_range f n && l = f + n *)
	let n = ref n in
	let l = ref l in
	while not (zero !n) do
	  n := predecessor !n;
	  l := predecessor !l
	done;
	!l

let find_backward_if f l p =
	(* Precondtion: exc f,inc l is a readable bounded half-open on left range *)
	let l = ref l in
	let l_pre = ref (predecessor !l) in
	while !l <> f && not (p (source l_pre)) do
	  l := predecessor !l;
	  l_pre := predecessor !l
	done;
	!l

(* Ex. 6.8 *)
(* Ex. 6.9 *)

