let power_unary x n f =
	(*
	 * Precondition:
	 *  n >= 0
	 *  && (i : int)
	 *  && 0 < i <= n
	 * => f_(i) x is defined
	 *)
	(* use local mutables of x and n *)
	let x = ref x in
	let n = ref n in
	while !n <> Int.zero do
	  n := !n - Int.one;
	  x := f !x
	done;
	!x

let distance x y f =
	(*
	 * Precondition:
	 *  y is reachable from x under f
	 *)
	let n = ref Int.zero in
	let x = ref x in
	while !x <> y do
	  x := f !x;
	  n := !n + Int.one (* or use: incr n *)
	done;
	!n

let collision_point x f p =
	if not (p x)
	then x
	else
	let slow = ref x in
	let fast = ref (f x) in
	try
	while !fast <> !slow do
	  slow := f !slow;
	  if not (p !fast) then raise Exit;
	  fast := f !fast;
	  if not (p !fast) then raise Exit;
	  fast := f !fast
	done;
	!fast
	with Exit -> !fast

let terminating x f p =
	(*
	 * Precondition:
	 * p x <=> f x is defined
	 *)
	not (p (collision_point x f p))

let collision_point_nonterminating_orbit x f =
	let slow = ref x in
	let fast = ref (f x) in
	while !fast <> !slow do
	  slow := f !slow;
	  fast := f !fast;
	  fast := f !fast
	done;
	!fast

let circular_nonterminating_orbit x f =
	x = f (collision_point_nonterminating_orbit x f)

let circular x f p =
	(*
	 * Precondition:
	 * p x <=> f x is defined
	 *)
	let y = collision_point x f p in
	p y && x = f y

let convergent_point x0 x1 f =
	(*
	 * Precondition:
	 * n in Distance_type(F)
	 *  n >= 0
	 *  && f^(n) x0 = f^(n) x1
	 *)
	let x0 = ref x0 in
	let x1 = ref x1 in
	while !x0 <> !x1 do
	  x0 := f !x0;
	  x1 := f !x1
	done;
	!x0

let connection_point_nonterminating_orbit x f =
	convergent_point x (f (collision_point_nonterminating_orbit x f)) f

let connection_point x f p =
	let y = collision_point x f p in
	if not (p y)
	then y
	else convergent_point x (f y) f

let orbit_structure_nonterminating_orbit x f =
	let y = connection_point_nonterminating_orbit x f in
	((distance x y f),(distance (f y) y f),y)

let orbit_structure x f p =
	(*
	 * Precondition:
	 * p x <-> f x is defined
	 *)
	let y = connection_point x f p in
	let m = distance x y f in
	let n = Int.zero in
	(*
	 * Terminating: m = h - 1 && n = 0
	 * Otherwise: m = h && n = c - 1
	 *)
	(m,(if p y then distance (f y) y f else n),y)

