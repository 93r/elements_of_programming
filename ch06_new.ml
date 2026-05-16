open Iter

(*let do_while f p = f (); while p () do f () done*)
let do_while f p = let r = ref (f ()) in while p () do r := f () done; !r

let do_while_env env f p = f env; while p env do f env done

module ReadableRange (I : ForwardIterator) =
	struct
	  module E = I.Element
	  module N = I.Distance

	  let for_each f l proc =
	    (* Precondition: readable_bounded_range f l *)
	    let f = ref f in
	    while not (I.equal !f l) do
	      proc (I.source !f);
	      f := I.succ !f
	    done
	    (* ; proc *)

	  let find f l x =
	    (* Precondition: readable_bounded_range f l *)
	    let f = ref f in
	    while not (I.equal !f l) && not (E.equal (I.source !f) x) do
	      f := I.succ !f
	    done;
	    !f

	  let find_if f l p =
	    (* Precondition: readable_bounded_range f l *)
	    let f = ref f in
	    while not (I.equal !f l) && not (p (I.source !f)) do
	      f := I.succ !f
	    done;
	    !f

	  let find_if_not f l p =
	    (* Precondition: readable_bounded_range f l *)
	    let f = ref f in
	    while not (I.equal !f l) && p (I.source !f) do
	      f := I.succ !f
	    done;
	    !f

(* Ex. 6.1 --> done *)
	  let all f l p =
	    (* Precondition: readable_bounded_range f l *)
	    I.equal (find_if_not f l p) l

	  let none f l p =
	    (* Precondition: readable_bounded_range f l *)
	    I.equal (find_if f l p) l

	  let not_all f l p =
	    (* Precondition: readable_bounded_range f l *)
	    not (I.equal (find_if_not f l p) l)

	  let any f l p =
	    (* Precondition: readable_bounded_range f l *)
	    not (I.equal (find_if f l p) l)
(* Ex. 6.1 --> done *)

	  let count_if f l p j =
	    (* Precondition: readable_bounded_range f l *)
	    let (f,j) = (ref f,ref j) in
	    while not (I.equal !f l) do
	      if p (I.source !f) then j := N.succ !j;
	      f := I.succ !f
	    done;
	    !j

	  (* Ex. 6.2
	  let count_if_fn f l p =
	    (* Precondition: readable_bounded_range f l *)
	    let n = ref (N.zero) in
	    ignore (for_each f l (fun x -> if p x then n := N.succ !n));
	    !n
	    Ex. 6.2 *)

	  let reduce_nonempty f l op func =
	    (* Precondition: bounded_range f l && f <> l *)
	    (* Precondition: partially_associative op *)
	    (* Precondition: forall x elem (inc f) (exc l) func x is defined *)
	    let f = ref f in
	    let r = ref (func !f) in
	    f := I.succ !f;
	    while not (I.equal !f l) do
	      r := op !r (func !f);
	      f := I.succ !f
	    done;
	    !r

	  let reduce f l op func z =
	    (* Precondition: bounded_range f l *)
	    (* Precondition: partially_associative op *)
	    (* Precondition: forall x elem (inc f) (exc l) func x is defined *)
	    if I.equal f l then z
	    else reduce_nonempty f l op func

	  let reduce_nonzeroes f l op func z =
	    (* Precondition: bounded_range f l && f <> l *)
	    (* Precondition: partially_associative op *)
	    (* Precondition: forall x elem (inc f) (exc l) func x is defined *)
	    let exception Ret_z in
	    let f = ref f in
	    try
	    let loop_body =
	      (fun () ->
	        if I.equal !f l then raise Ret_z;
	        let x_local = func !f in
	        f := I.succ !f;
		x_local)
	    in
	    let x = ref (loop_body ()) in
	    x := do_while loop_body (fun () -> E.equal !x z);
	    while not (I.equal !f l) do
	      let y = func !f in
	      if not (E.equal y z) then x := op !x y;
	      f := I.succ !f
	    done;
	    !x
	    with Ret_z -> z

	  let for_each_n f n proc =
	    (* Precondition: readable_weak_range f n *)
	    let (f,n) = (ref f,ref n) in
	    while not (N.equal !n N.zero) do
	      n := N.pred !n;
	      proc (I.source !f);
	      f := I.succ !f
	    done;
	    (proc,!f)

	  let find_n f n x =
	    (* Precondition: readable_weak_range f n *)
	    let (f,n) = (ref f,ref n) in
	    while not (N.equal !n N.zero || E.equal (I.source !f) x) do
	      n := N.pred !n;
	      f := I.succ !f
	    done;
	    (!f,!n)

(* Ex. 6.3 --> done (* function 'some' is named 'any' *) *)
	  let is_zero x = N.equal x N.zero
	  let is_not_zero x = not (is_zero x)

	  let find_n_if f n p =
	    (* Precondition: readable_weak_range f n *)
	    let (f,n) = (ref f,ref n) in
	    while is_not_zero !n && not (p (I.source !f)) do
	      n := N.pred !n;
	      f := I.succ !f
	    done;
	    (!f,!n)

	  let find_n_if_not f n p =
	    (* Precondition: readable_weak_range f n *)
	    let (f,n) = (ref f,ref n) in
	    while is_not_zero !n && p (I.source !f) do
	      n := N.pred !n;
	      f := I.succ !f
	    done;
	    (!f,!n)

	  let all_n f n p =
	    (* Precondition: readable_weak_range f n *)
	    let (_,m1) = find_n_if_not f n p in
	    N.equal m1 n

	  let none_n f n p =
	    (* Precondition: readable_weak_range f n *)
	    let (_,m1) = find_n_if f n p in
	    N.equal m1 n

	  let not_all_n f n p =
	    (* Precondition: readable_weak_range f n *)
	    let (_,m1) = find_n_if_not f n p in
	    not (N.equal m1 n)

	  let any_n f n p =
	    (* Precondition: readable_weak_range f n *)
	    let (_,m1) = find_n_if f n p in
	    not (N.equal m1 n)

	  let count_n_if f n p j =
	    (* Precondition: readable_weak_range f n *)
	    let (f,n,j) = (ref f,ref n,ref j) in
	    while is_not_zero !n do
	      if p (I.source !f) then j := N.succ !j;
	      n := N.pred !n;
	      f := I.succ !f
	    done;
	    !j

	  let reduce_nonempty_n f n op func =
	    (* Precondition: weak_range f n && is_not_zero n *)
	    (* Precondition: partially_associative op *)
	    (* Precondition: forall x elem (inc f) (exc (f + n)) func x is defined *)
	    let f = ref f in
	    let n = ref n in
	    let r = ref (func !f) in
	    f := I.succ !f;
	    n := N.pred !n;
	    while is_not_zero !n do
	      r := op !r (func !f);
	      n := N.pred !n;
	      f := I.succ !f
	    done;
	    !r

	  let reduce_n f n op func z =
	    (* Precondition: weak_range f n *)
	    (* Precondition: partially_associative op *)
	    (* Precondition: forall x elem (inc f) (exc (f + n)) func x is defined *)
	    if is_zero n then z
	    else reduce_nonempty_n f n op func

	  let reduce_nonzeroes_n f n op func z =
	    (* Precondition: weak_range f n *)
	    (* Precondition: partially_associative op *)
	    (* Precondition: forall x elem (inc f) (exc (f + n)) func x is defined *)
	    let exception Ret_z in
	    let f = ref f in
	    let n = ref n in
	    try
	    let loop_body =
	      (fun () ->
	        if is_zero !n then raise Ret_z;
	        let x_local = func !f in
	        n := N.pred !n;
	        f := I.succ !f;
		x_local
	      )
	    in
	    let x = ref (loop_body ()) in
	    (*
	    x := do_while loop_body (fun () -> E.equal !x z);
	    *)
	    while E.equal !x z do
	      x := loop_body ()
	    done;
	    while is_not_zero !n do
	      let y = func !f in
	      if not (E.equal y z) then x := op !x y;
	      n := N.pred !n;
	      f := I.succ !f
	    done;
	    !x
	    with Ret_z -> z

(* Ex. 6.3 --> done *)

	  let find_if_unguarded f p =
	    (* Precondition: (exists l) readable_bounded_range f l && any f l p *)
	    let f = ref f in
	    while not (p (I.source !f)) do f := I.succ !f done;
	    !f
	    (* Postcondition: p (source f) *)

	  let find_mismatch f0 l0 f1 l1 r =
	    (* Precondition: readable_bounded_range f0 l0 *)
	    (* Precondition: readable_bounded_range f1 l1 *)
	    let f0 = ref f0 in
	    let f1 = ref f1 in
	    while
	      not (I.equal !f0 l0)
	      && not (I.equal !f1 l1)
	      && r (I.source !f0) (I.source !f1)
	    do
	      f0 := I.succ !f0;
	      f1 := I.succ !f1
	    done;
	    (!f0,!f1)
	    (* Ex. 6.4 *)
	    (* Postcondition: f0 = l0 && f1 = l1 => no mismatch *)
	    (* Postcondition: f0 <> l0 || f1 <> l1 => mismatch *)
	    (* Ex. 6.4 *)

(* Ex. 6.5 --> done *)
	  let find_mismatch_n_i f0 n0 f1 l1 r =
	    (* Precondition: readable_counted_range f0 n0 *)
	    (* Precondition: readable_bounded_range f1 l1 *)
	    let f0 = ref f0 in
	    let n0 = ref n0 in
	    let f1 = ref f1 in
	    while
	      is_not_zero !n0
	      && not (I.equal !f1 l1)
	      && r (I.source !f0) (I.source !f1)
	    do
	      f0 := I.succ !f0;
	      n0 := N.pred !n0;
	      f1 := I.succ !f1
	    done;
	    (!f0,!n0,!f1)

	  let find_mismatch_i_n f0 l0 f1 n1 r =
	    (* Precondition: readable_bounded_range f0 l0 *)
	    (* Precondition: readable_counted_range f1 n1 *)
	    let f0 = ref f0 in
	    let f1 = ref f1 in
	    let n1 = ref n1 in
	    while
	      not (I.equal !f0 l0)
	      &&
	      is_not_zero !n1
	      && r (I.source !f0) (I.source !f1)
	    do
	      f0 := I.succ !f0;
	      f1 := I.succ !f1;
	      n1 := N.pred !n1
	    done;
	    (!f0,!f1,!n1)

	  let find_mismatch_n f0 n0 f1 n1 r =
	    (* Precondition: readable_counted_range f0 n0 *)
	    (* Precondition: readable_counted_range f1 n1 *)
	    let f0 = ref f0 in
	    let n0 = ref n0 in
	    let f1 = ref f1 in
	    let n1 = ref n1 in
	    while
	      is_not_zero !n0
	      &&
	      is_not_zero !n1
	      && r (I.source !f0) (I.source !f1)
	    do
	      f0 := I.succ !f0;
	      n0 := N.pred !n0;
	      f1 := I.succ !f1;
	      n1 := N.pred !n1
	    done;
	    (!f0,!n0,!f1,!n1)

(* Ex. 6.5 --> done *)

	  let find_adjacent_mismatch f l r =
	    (* Precondition: readable_bounded_range f l *)
	    if I.equal f l then l
	    else begin
	      let f = ref f in
	      let x = ref (I.source !f) in
	      f := I.succ !f;
	      while not (I.equal !f l) && r !x (I.source !f) do
		x := I.source !f;
		f := I.succ !f
	      done;
	      !f
	    end

	end

module IncreasingRange (I : ForwardIterator) =
	struct
	  module RR = ReadableRange (I)
	  module E = RR.E
	  module N = RR.N

	  let relation_preserving f l r =
	    (* Precondition: readable_bounded_range f l *)
	    I.equal l (RR.find_adjacent_mismatch f l r)

	  let strictly_increasing_range f l r =
	    (* Precondition: readable_bounded_range f l r && weak_ordering r *)
	    relation_preserving f l r

	  let complement_of_converse r =
	    (fun a b -> not (r b a))

	  let increasing_range f l r =
	    (* Precondition: readable_bounded_range f l r && weak_ordering r *)
	    relation_preserving f l (complement_of_converse r)

	  let partitioned f l p =
	    (* Precondition: readable_bounded_range f l *)
	    I.equal l (RR.find_if_not (RR.find_if f l p) l p)

	  (* Ex. 6.6 *)
	  let partitioned_n f n p =
	    (* Precondition: readable_counted_range f n *)
	    let (f0_0,n0_0) = RR.find_n_if f n p in
	    let (_,n0_1) = RR.find_n_if_not f0_0 (N.sub n n0_0) p in
	    N.equal N.zero n0_1
	  (* Ex. 6.6 *)

	end

module FwdIt (I : ForwardIterator) =
	struct
	  module E = I.Element
	  module N = I.Distance

	  let find_adjacent_mismatch_forward f l r =
	    (* Precondition: readable_bounded_range f l *)
	    if I.equal f l then l
	    else begin
	      let f = ref f in
	      let loop_body =
	        (fun () ->
		  let t = !f in
		  f := I.succ !f;
		  t
		)
	      in
	      let t = ref (loop_body ()) in
	      while not (I.equal !f l) && r (I.source !t) (I.source !f) do
	        t := loop_body ()
	      done; 
	      !f
	    end

	  let find_adjacent_mismatch = find_adjacent_mismatch_forward

	  let is_zero x = N.equal !x N.zero

	  let partition_point_n f n p =
	    (* readable_counted_range f n && partitioned_n f n p *)
	    let f = ref f in
	    let n = ref n in
	    while not (is_zero n) do
	      let h = N.half_nonnegative !n in
	      let m = I.advance !f h in
	      if p (I.source m) then n := h
	      else ( n := N.sub !n (N.succ h); f := I.succ !f )
	    done;
	    !f

	  let partition_point f l p =
	    (* Precondition: readable_bounded_range f l && partitioned f l p *)
	    partition_point_n f (I.distance f l) p

	  let lower_bound_predicate a r =
	    (fun x -> not (r x a))

	  let lower_bound_n f n a r =
	    (* Precondition: weak_ordering r && increasing_counted_range f n r *)
	    let p = lower_bound_predicate a r in
	    partition_point_n f n p

	  let upper_bound_predicate a r =
	    (fun x : bool -> r a x)

	  let upper_bound_n f n a r =
	    (* Precondition: weak_ordering r && increasing_counted_range f n r *)
	    let p = upper_bound_predicate a r in
	    partition_point_n f n p

	  (* Ex. 6.7 *)
	  let equal_range f n a r =
	    (* Precondition: weak_ordering r && increasing_counted_range f n r *)
	    let l = I.advance f n in
	    let lb = lower_bound_n f n a r in
	    if I.equal lb l || (not (r (I.source lb) a) && not (r a (I.source lb)))
	    then (lb,lb)
	    else (lb,upper_bound_n lb (I.distance lb l) a r)
	  (* Ex. 6.7 *)

	  let predicate_source p = fun i : bool -> p (I.source i)
	  let relation_source r = fun i0 i1 : bool -> r (I.source i0) (I.source i1)

	end

module BidirIt (I : BidirectionalIterator) =
	struct
	  module E = I.Element
	  module N = I.Distance

	  let find_backward_if f l p =
	    (* Precondition: (exc f) (inc l) is a readable
	     * bounded half-open on left range *)
	    let l = ref l in
	    while not (I.equal !l f) && not (p (I.source (I.pred !l))) do
	      l := I.pred !l
	    done;
	    !l

(* Ex. 6.8 --> done *)
	  let find_backward_if_v2 f l p =
	    (* Precondition: (exc f) (inc l) is a readable
	     * bounded half-open on left range *)
	    let l = ref l in
	    if not (I.equal !l f)
	    then begin
	      let l_prev = ref (I.pred !l) in
	      while not (I.equal !l f) && not (p (I.source !l_prev)) do
		l := !l_prev;
		(* not the best way to do it if I.pred has to be applied
		 * only once in the while loop,
		 * but see find_backward_if_v3
		 *)
		if not (I.equal !l_prev f)
		then l_prev := I.pred !l_prev
	      done
	    end;
	    !l

	  let find_backward_if_v3 f l p =
	    (* Precondition: (exc f) (inc l) is a readable
	     * bounded half-open on left range *)
	    let prev it = it := I.pred !it; !it in
	    let l_prev = ref l in
	    let l = ref l in
	    while not (I.equal !l f) && not (p (I.source (prev l_prev))) do
	      l := !l_prev
	    done;
	    !l
(* Ex. 6.8 --> done *)
(* Ex. 6.9 --> done *)
	  let is_palindrome f l =
	    let (f,l) = (ref f,ref l) in
	    let p = E.equal in
	    let prev it = it := I.pred !it; !it in
	    while
	      not (I.equal !f !l)
	      && not (I.equal !f (prev l))
	      && p (I.source !f) (I.source !l)
	    do
	      f := I.succ !f
	    done;
	    I.equal !f !l
(* Ex. 6.9 --> done *)

	end

(* Proj. 6.1 *)
(* Proj. 6.2 *)

