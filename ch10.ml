(* open Ch08 *)
open Iter
open Ch09_new

(* Ex. 10.1 *)
(* Ex. 10.2 *)

module Rearrangements (I : ForwardIterator) =
	struct
	  module Swap = Swapping (I) (I)

	  let cycle_to i f =
	    (* Precondition: The orbit of i under f is circular *)
	    (* Precondition: forall n (elem Nat) deref (f^n i) is defined *)
	    let k = ref (f i) in
	    while not (I.equal !k i) do
	      Swap.exchange_values i !k;
	      k := f !k
	    done

(* Ex. 10.3 *)

	  let cycle_from i f =
	    (* Precondition: The orbit of i under f is circular *)
	    (* Precondition: forall n (elem Nat) deref (f^n i) is defined *)
	    let tmp = I.source i in
	    let j = ref i in
	    let k = ref (f i) in
	    while not (I.equal !k i) do
	      I.sink !j (I.source !k);
	      j := !k;
	      k := f !k
	    done;
	    I.sink !j tmp

(* Ex. 10.4 *)
(* Ex. 10.5 *)

	end

module ReverseAlgoIdx (I : RandomAccessIterator) =
	struct
	  module N = I.Distance
	  module Swap = Swapping (I) (I)

	  let reverse_n_indexed f n =
	    (* Precondition: mutable_counted_range f n *)
	    let i = ref (N.zero) in
	    let n = ref n in
	    n := N.pred !n;
	    while N.compare !i !n < 0 do
	      (* n = (n_original - 1) - i *)
	      Swap.exchange_values (I.advance f !i) (I.advance f !n);
	      i := N.succ !i;
	      n := N.pred !n
	    done

	end

module ReverseAlgoBidir (I : BidirectionalIterator) =
	struct
	  module Swap = Swapping (I) (I)
	  module SwapRev = SwappingReverse (I) (I)
	  module N = SwapRev.Swap.N

	  let reverse_bidirectional f l =
	    (* Precondition: mutable_bounded_range f l *)
	    let f = ref f in
	    let l = ref l in
	    let exception Return in
	    try
	    while true do
	      if I.equal !f !l then raise Return;
	      l := I.pred !l;
	      if I.equal !f !l then raise Return;
	      Swap.exchange_values !f !l;
	      f := I.succ !f
	    done;
	    assert false
	    with Return -> ()

	  let reverse_n_bidirectional f l n =
	    (* Precondition: mutable_bounded_range f l && 0 <= n <= (l - f) *)
	    SwapRev.reverse_swap_ranges_n l f (N.half_nonnegative n)

	end

module ReverseAlgoFwdBidir =
	functor
	  (I : BidirectionalIterator) (* I owe you version that works with (I : ForwardIterator) *)
	  (B : BidirectionalIterator)
	  (N : Integer)
	->
	struct
	  module Copy = Copying (B) (B)
	  module CopyBack = Copying_backward (B) (B)
	  (* module Swap = Swapping (I) (B) (N) *)
	  module Swap = Swapping (B) (B)
	  module N = Copy.N
	  module Cnt = Integer (N)

	  let reverse_n_with_buffer f_i n f_b =
	    (* Precondition: mutable_counted_range f_i n *)
	    (* Precondition: mutable_counted_range f_b n *)
	    CopyBack.reverse_copy f_b (snd (Copy.copy_n f_i n f_b)) f_i

	  let advance f n =
		let f = ref f in
		let n = ref n in
		while Cnt.count_down n do f := B.succ !f done; (* should B.succ I.succ ? *)
		!f

	  let rec reverse_n_forward f n =
	    (* Precondition: mutable_counted_range f n *)
	    if N.compare n (N.add N.one N.one) < 0 then advance f n
	    else begin
	      let h = N.half_nonnegative n in
	      let n_mod_2 = N.sub n (N.twice h) in
	      let m = ref (advance (reverse_n_forward f h) n_mod_2) in
	      let l = reverse_n_forward !m h in
	      let f = ref f in
	      ignore (Swap.swap_ranges_n f m h);
	      l
	    end

	  let rec reverse_n_adaptive f_i n_i f_b n_b =
	    (* Precondition: mutable_counted_range f_i n_i *)
	    (* Precondition: mutable_counted_range f_b n_b *)
	    if N.compare n_i (N.add N.one N.one) < 0 then advance f_i n_i
	    else
	      if not (N.compare n_i n_b > 0)
	      then reverse_n_with_buffer f_i n_i f_b
	      else begin
		let h_i = N.half_nonnegative n_i in
		let n_mod_2 = N.sub n_i (N.twice h_i) in
		let m_i = advance (reverse_n_adaptive f_i h_i f_b n_b) n_mod_2 in
		let l_i = reverse_n_adaptive m_i h_i f_b n_b in
		let f_i = ref f_i in
		let m_i = ref m_i in
		ignore (Swap.swap_ranges_n f_i m_i h_i);
		l_i
	      end

(* Ex. 10.6 *)

	end

module RotateAlgo (R : RandomAccessIterator) =
	struct
	  module Rearrange = Rearrangements (R)
	  module Rev = ReverseAlgoBidir (R)
	  module N = Rev.N
	  module Cnt = Integer (N)
	  module Copy = Copying (R) (R)
	  module CopyRev = Copying_backward (R) (R)
	  module Swap = Rev.Swap
	  module SwapRev = Rev.SwapRev

	  let k_rotate_from_permutation_random_access f m l =
	    (* Precondition: bounded_range f l && m elem (inc f) (exc l) *)
	    let k = R.distance m l in
	    let n_minus_k = R.distance f m in
	    let m_prime = R.advance f (R.distance m l) in
	    (fun x ->
	      (* Precondition: x elem (inc f) (exc l) *)
	      if R.compare x m_prime < 0 then R.advance x n_minus_k
	      else R.advance x (N.neg k)
	    )

	  let k_rotate_from_permutation_indexed f m l =
	    (* Precondtion: bounded_range f l && m elem (inc f) (exc l) *)
	    let k = R.distance m l in
	    let n_minus_k = R.distance f m in
	    (fun x ->
	      (* Precondition: x elem (inc f) (exc l) *)
	      let i = R.distance f x in
	      if N.compare i k < 0 then R.advance x n_minus_k
	      else R.advance f (N.sub i k)
	    )

	  let rotate_cycles f m l from =
	    (* Precondition: mutable_bounded_range f l && m elem (inc f) (inc l) *)
	    (* Precondition: from is a from_permutation on (inc f) (exc l) *)
	    let d = ref (N.gcd (R.distance f m) (R.distance m l)) in
	    while Cnt.count_down d do
	      Rearrange.cycle_from (R.advance f !d) from
	    done;
	    R.advance f (R.distance m l)

	  let rotate_indexed_nontrivial f m l =
	    (* Precondition: mutable_bounded_range f l && f < m < l *)
	    let p = k_rotate_from_permutation_indexed f m l in
	    rotate_cycles f m l p

	  let rotate_random_access_nontrivial f m l =
	    (* Precondition: mutable_bounded_range f l && f < m < l *)
	    let p = k_rotate_from_permutation_random_access f m l in
	    rotate_cycles f m l p

	  let rotate_bidirectional_nontrivial f m l =
	    (* Precondition: mutable_bounded_range f l && f < m < l *)
	    Rev.reverse_bidirectional f m;
	    Rev.reverse_bidirectional m l;
	    let (p_m0,p_m1) = SwapRev.reverse_swap_ranges_bounded m l f m in
	    Rev.reverse_bidirectional p_m1 p_m0;
	    if R.equal m p_m0 then p_m1 else p_m0

	  let rotate_forward_annotated f m l =
	    (* Precondition: mutable_bounded_range f l && f < m < l *)
	    let a = ref (R.distance f m) in
	    let b = ref (R.distance m l) in
	    let m = ref m in
	    let exception Return in
	    try
	    while true do
	      let (p_m0,p_m1) = Swap.swap_ranges_bounded f !m !m l in
	      if R.equal p_m0 !m && R.equal p_m1 l
	      then ( assert (N.equal !a !b); raise Return );
	      let f = p_m0 in
	      if R.equal f !m
	      then (
		assert (N.compare !b !a > 0);
		m := p_m1;
		b := N.sub !b !a
	      )
	      else (
		assert (N.compare !a !b > 0);
		a := N.sub !a !b
	      )
	    done
	    with Return -> ()

	  let rotate_forward_step f m l =
	    (* Precondition: mutable_bounded_range f l && f < m < l *)
	    let c = m in
	    Swap.swap_step f c;
	    if R.equal !f !m then m := !c;
	    while not (R.equal !c l) do
	      Swap.swap_step f c;
	      if R.equal !f !m then m := !c;
	    done

	  let rotate_forward_nontrivial f m l =
	    (* Precondition: mutable_bounded_range f l && f < m < l *)
	    let f = ref f in
	    let m = ref m in
	    rotate_forward_step f m l;
	    let m_prime = !f in
	    while not (R.equal !m l) do
	      rotate_forward_step f m l
	    done;
	    m_prime

(* Ex. 10.7 *)

	  let rotate_partial_nontrivial f m l =
	    (* Precondition: mutable_bounded_range f l && f < m < l *)
	    Swap.swap_ranges m l f

	  let rotate_with_buffer_nontrivial f m l f_b =
	    (* Precondition: mutable_bounded_range f l && f < m < l *)
	    (* Precondition: mutable_counted_range f_b (l - f) *)
	    let l_b = Copy.copy f m f_b in
	    let m_prime = Copy.copy m l f in
	    ignore (Copy.copy f_b l_b m_prime);
	    m_prime

	  let rotate_with_buffer_backward_nontrivial f m l f_b =
	    (* Precondition: mutable_bounded_range f l && f < m < l *)
	    (* Precondition: mutable_counted_range f_b (l - f) *)
	    let l_b = Copy.copy m l f_b in
	    ignore (CopyRev.copy_backward f m l);
	    Copy.copy f_b l_b f

	  let rotate f m l =
	    (* Precondition: mutable_bounded_range f l && f < m < l *)
	    rotate_random_access_nontrivial f m l

	end

(* Proj. 10.1 *)
(* Proj. 10.2 *)

