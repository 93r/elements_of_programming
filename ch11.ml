open Ch08
open Ch09
open Ch10

let do_while f p = f (); while p () do f() done

module ReadableRanges (I : ForwardIterator) =
	struct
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
	        if I.equal !f l then raise Ret_z;
	        f := I.succ !f
	      )
	      (fun () ->
	        if !x = z
	        then (x := func !f; true)
	        else false
	      );
	    while not (I.equal !f l) do
	      let y = func !f in
	      if y <> z then x := op !x y;
	      f := I.succ !f
	    done;
	    !x
	    with
	      | Ret_z -> z

	end

module PartitionFwd (I : ForwardIterator) (N : Integer) =
	struct
(* Ex. 11.1 *)
(* Ex. 11.2 *)

	  module Swap = Swapping (I) (I) (N)
	  module Copy = Copying (I) (I) (N)
	  module ReadRange = ReadableRanges (I)

	  let find_if f l p = (* should come from module Ch06 *)
	    (* Precondition: readable_bounded_range f l *)
	    let f = ref f in
	    while not (I.equal !f l) && not (p (I. source !f)) do
	      f := I.succ !f
	    done;
	    !f

	  let find_if_not f l p = (* should come from module Ch06 *)
	    (* Precondition: readable_bounded_range f l *)
	    let f = ref f in
	    while not (I.equal !f l) && p (I. source !f) do
	      f := I.succ !f
	    done;
	    !f

	  let partition_semistable f l p =
	    (* Precondition: mutable_bounded_range f l *)
	    let i = ref (find_if f l p) in
	    if I.equal !i l then !i
	    else begin
	      let exception Return of I.t in
	      try
	      let j = ref (I.succ !i) in
	      while true do
		j := find_if_not !j l p;
		if I.equal !j l then raise (Return !i);
		Swap.swap_step i j
	      done
	      ; assert false
	      with Return i -> i
	    end

(* Ex. 11.3 *)
(* Ex. 11.4 *)
(* Ex. 11.5 *)

	  let partition_stable_with_buffer f l f_b p =
	    (* Precondition: mutable_bounded_range f l *)
	    (* Precondition: mutable_bounded_range f_b (l - f) *)
	    let (x_m0,x_m1) = Copy.partition_copy f l f f_b p in
	    ignore (Copy.copy f_b x_m1 x_m0);
	    x_m0

	  let partition_stable_singleton f p =
	    (* Precondition: readable_bounded_range f (succ f) *)
	    let f = ref f in
	    let l = I.succ !f in
	    if not (p (I.source !f)) then f := l;
	    (!f,l)

	  let partition_stable_singleton_alternative f p =
	    (* Precondition: readable_bounded_range f (succ f) *)
	    let l = I.succ f in
	    (if not (p (I.source f)) then l else f),l

	  let rotate_forward_step f m l =
	    (* Precondition: mutable_bounded_range f l && f < m < l *)
	    let c = m in
	    Swap.swap_step f c;
	    if I.equal !f !m then m := !c;
	    while not (I.equal !c l) do
	      Swap.swap_step f c;
	      if I.equal !f !m then m := !c;
	    done

	  let rotate_forward_nontrivial f m l =
	    (* Precondition: mutable_bounded_range f l && f < m < l *)
	    let f = ref f in
	    let m = ref m in
	    rotate_forward_step f m l;
	    let m_prime = !f in
	    while not (I.equal !m l) do
	      rotate_forward_step f m l
	    done;
	    m_prime

	  let rotate = rotate_forward_nontrivial

	  let combine_ranges (x_m0,x_m1) (y_m0,y_m1) : I.t * I.t =
	    (* Precondition: mutable_bounded_range x_m0 y_m0 *)
	    (* Precondition: x_m1 elem (inc x_m0) (inc y_m0) *)
	    ((rotate x_m0 x_m1 y_m0),y_m1)

	  let rec partition_stable_n_nonempty f n p =
	    (* Precondition: mutable_counted_range f n && n > 0 *)
	    if N.equal n N.one then partition_stable_singleton f p
	    else
	      let h = N.half_nonnegative n in
	      let (_,x_m1) as x = partition_stable_n_nonempty f h p in
	      let y = partition_stable_n_nonempty x_m1 (N.sub n h) p in
	      combine_ranges x y

	  let partition_stable_n f n p =
	    (* Precondition: mutable_counted_range f n *)
	    if N.equal n N.zero then (f,f)
	    else partition_stable_n_nonempty f n p

(* Ex. 11.10 *)

	  let partition_trivial p =
	    (fun i -> partition_stable_singleton i p)

	  let add_to_counter f l op x z =
	    (* this function is questionable in its structure *)
	    if x = z then z
	    else begin
	      let f = ref f in
	      let x = ref x in
	      let exception Return_x in
	      let exception Return_z in
	      try
	      while not (I.equal !f l) do
		if (I.source !f) = z then (
		  I.sink !f !x;
		  raise Return_z
		);
		x := op (I.source !f) !x;
		I.sink !f z;
		f := I.succ !f
	      done; assert false
	      with
	        | Return_x -> !x
	        | Return_z -> z
	    end

	  (*
	  let counter_machine op z =
	    (* Precondition: must not be called more than 2^64 - 1 times *)
	    (* f expected here *)
	    (fun x ->
	      let tmp = add_to_counter f l op x z in
	      if tmp <> z then begin
		I.sink l tmp;
		l := I.succ !l
	      end
	    )*)

	  let transpose_operation op =
	    (fun x y -> op y x)

	  let reduce_balanced f l op func z =
	    (* Precondition: bounded_range f l && (l - f) < 2^64 *)
	    (* Precondition: partially_associative op *)
	    (* Precondition: forall x elem (inc f) (exc l) fun x is defined *)
	    (*let c = counter_machine op z in*)
	    let f = ref f in
	    while not (I.equal !f l) do
	      (*c (func !f);*)
	      f := I.succ !f
	    done;
	    let t_op = transpose_operation op in
	    let c_f = !f in
	    let c_l = l in
	    ReadRange.reduce_nonzeroes c_f c_l t_op func z

	  let partition_stable_iterative f l p =
	    (* Precondition: bounded_range f l && (l - f) < 2^64 *)
	    reduce_balanced
	      f l
	      (fun x y -> combine_ranges x y)
	      (partition_trivial p)
	      (f,f)

(* Ex. 11.11 *)
(* Ex. 11.12 *)
(* Ex. 11.13 *)

	end

module PartitionBidir (I : BidirectionalIterator) (N : Integer) =
	struct
	  module PartFwd = PartitionFwd (I) (N)
	  module Swap = PartFwd.Swap
	  module SwapRev = SwappingReverse (I) (I) (N)
	  module Rev = ReverseAlgoBidir (I) (N)

	  let find_if = PartFwd.find_if

	  let find_backward_if f l p = (* should come from module Ch06 *)
	    (* Precondition: (exc f) (inc l) is a readable bounded
	     * half-open on left range *)
	    let l = ref l in
	    while I.equal !l f && not (p (I.source (I.pred !l))) do
	      l := I.pred !l
	    done;
	    !l

	  let find_backward_if_not f l p = find_backward_if f l (fun x -> not (p x))

	  let partition_bidirectional f l p =
	    (* Precondtion: mutable_bounded_range f l *)
	    let f = ref f in
	    let l = ref l in
	    let exception Return in
	    try
	    while true do
	      f := find_if !f !l p;
	      l := find_backward_if_not !f !l p;
	      SwapRev.reverse_swap_step l f
	    done
	    ; assert false
	    with Return -> !f

(* Ex. 11.6 *)
(* Ex. 11.7 *)
(* Ex. 11.8 *)
(* Ex. 11.9 *)

	  let rotate_bidirectional_nontrivial f m l =
	    (* Precondition: mutable_bounded_range f l && f < m < l *)
	    Rev.reverse_bidirectional f m;
	    Rev.reverse_bidirectional m l;
	    let (p_m0,p_m1) = SwapRev.reverse_swap_ranges_bounded m l f m in
	    Rev.reverse_bidirectional p_m1 p_m0;
	    if I.equal m p_m0 then p_m1 else p_m0

	  let rotate = rotate_bidirectional_nontrivial

	end

module Merging (I : ForwardIterator) (B : ForwardIterator) (N : Integer) =
	struct
	  module Partition = PartitionFwd (I) (N)
	  module Copy = Partition.Copy
	  module Cnt = Copy.Cnt

	  let advance f n =
	    let f = ref f in
	    let n = ref n in
	    while Cnt.count_down n do
	      f := I.succ !f
	    done;
	    !f

	  let distance f l =
	    let f = ref f in
	    let n = ref (N.zero) in
	    while not (I.equal !f l) do
	      n := N.succ !n;
	      f := I.succ !f
	    done;
	    !n

	  let partition_point_n f n p =
	    (* Precondition: readable_counted_range f n && partition_n f n p *)
	    let f = ref f in
	    let n = ref n in
	    while not (N.equal !n N.zero) do
	      let h = N.half_nonnegative !n in
	      let m = advance !f !n in
	      if p (I.source m)
	      then n := h
	      else ( n := N.sub !n (N.succ h); f := I.succ m )
	    done;
	    !f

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

(* Parts of Ch. 11 missing here *)

	  let merge_n_with_buffer f0 n0 f1 n1 f_b r =
	    (* Precondition: mergeable f0 n0 f1 n1 *)
	    (* Precondition: mutable_counted_range f_b n0 *)
	    ignore (Copy.copy_n f0 n0 f_b);
	    (* this should be Copy.merge_copy_n instead !!! *)
	    Copy.merge_copy f_b (advance f_b n0) f1 (advance f1 n1) f0 r

	  let rec sort_n_with_buffer f n f_b r =
	    (* Precondition: mutable_counted_range f n && weak_ordering r *)
	    (* Precondition: mutable_counted_range f_b (ceil n/2) *)
	    let h = N.half_nonnegative n in
	    if N.equal h N.zero then advance f n
	    else begin
	      let m = sort_n_with_buffer f h f_b r in
	      ignore (sort_n_with_buffer m (N.sub n h) f_b r);
	      merge_n_with_buffer f h m (N.sub n h) f_b r
	    end

	  let merge_n_step_0 f0 n0 f1 n1 r f0_0 n0_0 f0_1 n0_1 f1_0 n1_0 f1_1 n1_1 =
	    (* Precondition: mergeable f0 n0 f1 n1 r *)
	    f0_0 := f0;
	    n0_0 := N.half_nonnegative n0;
	    f0_1 := advance !f0_0 !n0_0;
	    f1_1 := lower_bound_n f1 n1 (I.source !f0_1) r;
	    f1_0 := Partition.rotate !f0_1 f1 !f1_1;
	    n0_1 := distance !f0_1 !f1_0;
	    f1_0 := I.succ !f1_0;
	    n1_0 := N.pred (N.sub n0 !n0_0);
	    n1_1 := N.sub n1 !n0_1

	  let merge_n_step_1 f0 n0 f1 n1 r f0_0 n0_0 f0_1 n0_1 f1_0 n1_0 f1_1 n1_1 =
	    (* Precondition: mergeable f0 n0 f1 n1 r *)
	    f0_0 := f0;
	    n0_1 := N.half_nonnegative n1;
	    f1_1 := advance f1 !n0_1;
	    f0_1 := upper_bound_n f0 n0 (I.source !f1_1) r;
	    f1_1 := I.succ !f1_1;
	    f1_0 := Partition.rotate !f0_1 f1 !f1_1;
	    n0_0 := distance !f0_0 !f0_1;
	    n1_0 := N.sub n0 !n0_0;
	    n1_1 := N.pred (N.sub n1 !n0_1)

	  let rec merge_n_adaptive f0 n0 f1 n1 f_b n_b r =
	    (* Precondition: mergeable f0 n0 f1 n1 r *)
	    (* Precondition: mutable_counted_range f_b n_b *)
	    let exception Return of I.t in
	    try
	    if N.equal n0 N.zero || N.equal n1 N.zero
	    then raise (Return (advance f0 (N.add n0 n1)));
	    if N.compare n0 n_b <= 0
	    then raise (Return (merge_n_with_buffer f0 n0 f1 n1 f_b r));
	    let f0_0 = ref f0 in let f0_1 = ref f0 in
	    let f1_0 = ref f1 in let f1_1 = ref f1 in
	    let n0_0 = ref n0 in let n0_1 = ref n0 in
	    let n1_0 = ref n1 in let n1_1 = ref n1 in
	    (
	    if N.compare n0 n1 < 0
	    then
	      merge_n_step_0
	        f0 n0 f1 n1 r
		f0_0 n0_0 f0_1 n0_1
		f1_0 n1_0 f1_1 n1_1
	    else
	      merge_n_step_1
	        f0 n0 f1 n1 r
		f0_0 n0_0 f0_1 n0_1
		f1_0 n1_0 f1_1 n1_1
	    );
	    ignore (merge_n_adaptive !f0_0 !n0_0 !f0_1 !n0_1 f_b n_b r);
	    merge_n_adaptive !f1_0 !n1_0 !f1_1 !n1_1 f_b n_b r;
	    with Return i -> i

	  let rec sort_n_adaptive f n f_b n_b r =
	    (* Precondition: mutable_counted_range f n && weak_ordering r *)
	    (* Precondition: mutable_counted_range f_b n_b *)
	    let h = N.half_nonnegative n in
	    if N.equal h N.zero
	    then advance f n
	    else begin
	      let m = sort_n_adaptive f h f_b n_b r in
	      ignore (sort_n_adaptive m (N.sub n h) f_b n_b r);
	      merge_n_adaptive f h m (N.sub n h) f_b n_b r
	    end

	  let sort_n f n r =
	    (* Precondition: mutable_counted_range f n && weak_ordering r *)
	    (*let buf = ??? in*)
	    sort_n_adaptive f n

	end

