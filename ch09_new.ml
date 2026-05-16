open Iter
open Ch06_new
(* open Ch08 *)

module type Integer =
	sig
	  type t
	  val zero : t
	  val one : t
	  val equal : t -> t -> bool
	  val compare : t -> t -> int
	  val succ : t -> t
	  val pred : t -> t
	  val half_nonnegative : t -> t
	  val twice : t -> t
	  val add : t -> t -> t
	  val sub : t -> t -> t
	  val is_zero : t -> bool
	  val is_not_zero : t -> bool
	end

module Integer (N : Integer) =
	struct
	  let is_zero x = N.equal x N.zero
	  let is_not_zero x = not (is_zero x)

	  let count_down n =
	    (* Precondition: n >= 0 *)
	    if is_zero !n then false
	    else begin
	      n := N.pred !n;
	      true
	    end

	  let count_to_zero n =
	    if is_zero !n then false
	    else begin
	      let move =
	        if N.compare !n N.zero < 0
	        then N.succ
	        else N.pred
	      in
	      n := move !n;
	      true
	    end

	end

module Copying
	= functor
	(I : ForwardIterator)
	(O : ForwardIterator
	  with module Element := I.Element
	  and type element_t := I.element_t
	)
	->
	struct
	  module FwdIt = Ch06_new.FwdIt (I)
	  module N = I.Distance
	  module Cnt = Integer (N)

	  let copy_step f_i f_o =
	    (* Precondition: source f_i && sink f_o are defined *)
	    O.sink !f_o (I.source !f_i);
	    f_i := I.succ !f_i;
	    f_o := O.succ !f_o

	  let copy f_i l_i f_o =
	    (* Precondition: not_overlapped_forward f_i l_i f_o (f_o + (l_i - f_i)) *)
	    let f_i = ref f_i in
	    let f_o = ref f_o in
	    while not (I.equal !f_i l_i) do
	      copy_step f_i f_o
	    done;
	    !f_o

	  let copy_bounded f_i l_i f_o l_o =
	    (* Precondition: not_overlapped_forward f_i l_i f_o l_o *)
	    let f_i = ref f_i in
	    let f_o = ref f_o in
	    while not (I.equal !f_i l_i || O.equal !f_o l_o) do
	      copy_step f_i f_o
	    done;
	    (!f_i,!f_o)

	  let copy_n f_i n f_o =
	    (* Precondition: not_overlapped_forward f_i (f_i + n) f_o (f_o + n) *)
	    let f_i = ref f_i in
	    let n = ref n in
	    let f_o = ref f_o in
	    while Cnt.count_down n do
	      copy_step f_i f_o
	    done;
	    (!f_i,!f_o)

	  let copy_select f_i l_i f_t p =
	    (* Precondition: not_overlapped_forward f_i l_i f_t (f_t + n_t) *)
	    (* where n_t is an upper bound for the number of iterators satisfying p *)
	    let f_i = ref f_i in
	    let f_t = ref f_t in
	    while not (I.equal !f_i l_i) do
	      if p (!f_i) then copy_step f_i f_t
	      else f_i := I.succ !f_i
	    done;
	    !f_t

	  let copy_if f_i l_i f_t p =
	    (* Precondition: same as for copy_select *)
	    let ps = FwdIt.predicate_source p in
	    copy_select f_i l_i f_t ps

	  let split_copy f_i l_i f_f f_t p =
	    (* Precondition: see the book p. 158 *)
	    let f_i = ref f_i in
	    let f_f = ref f_f in
	    let f_t = ref f_t in
	    while not (I.equal !f_i l_i) do
	      if p !f_i then copy_step f_i f_t
	      else copy_step f_i f_f
	    done;
	    (!f_f,!f_t)

(* Ex. 9.2 *)

	  let partition_copy f_i l_i f_f f_t p =
	    (* Precondition: same as split_copy *)
	    let ps = FwdIt.predicate_source p in
	    split_copy f_i l_i f_f f_t ps

	  let combine_copy f_i0 l_i0 f_i1 l_i1 f_o r =
	    (* Precondition: set the book p. 160 *)
	    let f_i0 = ref f_i0 in
	    let f_i1 = ref f_i1 in
	    let f_o = ref f_o in
	    while not (I.equal !f_i0 l_i0 || I.equal !f_i1 l_i1) do
	      if r !f_i1 !f_i0 then copy_step f_i1 f_o
	      else copy_step f_i0 f_o
	    done;
	    copy !f_i1 l_i1 (copy !f_i0 l_i0 !f_o)

(* Ex. 9.3 *)

	  let merge_copy f_i0 l_i0 f_i1 l_i1 f_o r =
	    (* Precondition: in addition to that for combine_copy *)
	    (*   weak_ordering r *)
	    (*   increasing_range f_i0 l_i0 && increasing_range f_i1 l_i1 *)
	    let rs = FwdIt.relation_source r in
	    combine_copy f_i0 l_i0 f_i1 l_i1 f_o rs

	end

module Copying_backward
	= functor
	  (I : BidirectionalIterator)
	  (O : BidirectionalIterator
	    with module Element := I.Element
	    and type element_t := I.element_t
	  )
	->
	struct
	  module FwdIt = Ch06_new.FwdIt (I)
	  module N = I.Distance
	  module Copy = Copying (I) (O)
	  module Cnt = Copy.Cnt

	  let copy_backward_step l_i l_o =
	    (* Precondition: source (pred l_i) && sink (pred l_o) are defined *)
	    l_i := I.pred !l_i;
	    l_o := O.pred !l_o;
	    O.sink !l_o (I.source !l_i)

	  let copy_backward f_i l_i l_o =
	    (* Precondition: not_overlapped_backward f_i l_i (l_o - (l_i - f_i)) l_o *)
	    let l_i = ref l_i in
	    let l_o = ref l_o in
	    while not (I.equal f_i !l_i) do
	      copy_backward_step l_i l_o
	    done;
	    !l_o

	  let reverse_copy_step l_i f_o =
	    (* Precondition: source (pred l_i) && sink f_o are defined *)
	    l_i := I.pred !l_i;
	    O.sink !f_o (I.source !l_i);
	    f_o := O.succ !f_o

	  let reverse_copy_backward_step f_i l_o =
	    (* Precondition: source f_i && sink (pred l_o) are defined *)
	    l_o := O.pred !l_o;
	    O.sink !l_o (I.source !f_i);
	    f_i := I.succ !f_i

	  let reverse_copy f_i l_i f_o =
	    (* Precondition: not_overlapped f_i l_i (f_o + (l_i - f_i)) *)
	    let l_i = ref l_i in
	    let f_o = ref f_o in
	    while not (I.equal f_i !l_i) do
	      reverse_copy_step l_i f_o
	    done;
	    !f_o

	  let reverse_copy_backward f_i l_i l_o =
	    (* Precondition: not_overlapped f_i l_i (l_o - (l_i - f_i)) l_o *)
	    let f_i = ref f_i in
	    let l_o = ref l_o in
	    while not (I.equal !f_i l_i) do
	      reverse_copy_backward_step f_i l_o
	    done;
	    !l_o

(* Ex. 9.1 *)

	  let combine_copy_backward f_i0 l_i0 f_i1 l_i1 l_o r =
	    (* Precondition: see the book p. 161 *)
	    let l_i0 = ref l_i0 in
	    let l_i1 = ref l_i1 in
	    let l_o = ref l_o in
	    while not (I.equal f_i0 !l_i0 || I.equal f_i1 !l_i1) do
	      if r (I.pred !l_i1) (I.pred !l_i0)
	      then copy_backward_step l_i0 l_o
	      else copy_backward_step l_i1 l_o
	    done;
	    copy_backward f_i0 !l_i0 (copy_backward f_i1 !l_i1 !l_o)

(* Ex. 9.4 *)

	  let merge_copy_backward f_i0 l_i0 f_i1 l_i1 l_o r =
	    (* Precondition: in addition to that for combine_copy_backward *)
	    (*   weak_ordering r && *)
	    (*   increasing_range f_i0 l_i0 && increasing_range f_i1 l_i1 *)
	    let rs = FwdIt.relation_source r in
	    combine_copy_backward f_i0 l_i0 f_i1 l_i1 l_o rs

(* Ex. 9.5 *)
(* Ex. 9.6 *)
	  let combine_copy_n f_i0 n_i0 f_i1 n_i1 f_o r =
	    let (f_i0,n_i0) = (ref f_i0,ref n_i0) in
	    let (f_i1,n_i1) = (ref f_i1,ref n_i1) in
	    let f_o = ref f_o in
	    while Cnt.count_down n_i0 && Cnt.count_down n_i1 do
	      if r !f_i1 !f_i0 then Copy.copy_step f_i1 f_o
	      else Copy.copy_step f_i0 f_o
	    done;
	    let (f_i0,f_o) = Copy.copy_n !f_i0 !n_i0 !f_o in
	    let (f_i1,f_o) = Copy.copy_n !f_i1 !n_i1 f_o in
	    (f_i0,f_i1,f_o)
(* Ex. 9.6 *)
(* Proj. 9.1 *)

	end

module Swapping
	= functor
	(I0 : ForwardIterator)
	(I1 : ForwardIterator
	  with module Element := I0.Element
	  and type element_t := I0.element_t
	)
	->
	struct
	  module N = I0.Distance
	  module Cnt = Integer (N)

	  let exchange_values x y =
	    let tmp = I0.source x in
	    I0.sink x (I1.source y);
	    I1.sink y tmp

(* Ex. 9.7 *)

	  let swap_step f0 f1 =
	    exchange_values !f0 !f1;
	    f0 := I0.succ !f0;
	    f1 := I1.succ !f1

	  let swap_ranges f0 l0 f1 =
	    (* Precondition: mutable_bounded_range f0 l0 *)
	    (* Precondition: mutable_bounded_range f1 (l0 - f0) *)
	    let f0 = ref f0 in
	    let f1 = ref f1 in
	    while not (I0.equal !f0 l0) do
	      swap_step f0 f1
	    done;
	    !f1

	  let swap_ranges_bounded f0 l0 f1 l1 =
	    (* Precondition: mutable_bounded_range f0 l0 *)
	    (* Precondition: mutable_bounded_range f1 l1 *)
	    let f0 = ref f0 in
	    let f1 = ref f1 in
	    while not (I0.equal !f0 l0 || I1.equal !f1 l1) do
	      swap_step f0 f1
	    done;
	    (!f0,!f1)

	  let swap_ranges_n f0 f1 n =
	    (* Precondition: mutable_counted_range f0 n *)
	    (* Precondition: mutable_counted_range f1 n *)
	    let n = ref n in
	    while Cnt.count_down n do
	      swap_step f0 f1
	    done;
	    (!f0,!f1)

	end

module SwappingReverse
	= functor
	(I0 : BidirectionalIterator)
	(I1 : BidirectionalIterator
	  with module Element := I0.Element
	  and type element_t := I0.element_t
	)
	->
	struct
	  module N = I0.Distance
	  module Swap = Swapping (I0) (I1)
	  module Cnt = Swap.Cnt

	  let reverse_swap_step l0 f1 =
	    (* Precondition: deref (pred l0) && deref f1 are defined *)
	    l0 := I0.pred !l0;
	    Swap.exchange_values !l0 !f1;
	    f1 := I1.succ !f1

	  let reverse_swap_ranges f0 l0 f1 =
	    (* Precondition: mutable_bounded_range f0 l0 *)
	    (* Precondition: mutable_bounded_range f1 (l0 - f0) *)
	    let l0 = ref l0 in
	    let f1 = ref f1 in
	    while not (I0.equal f0 !l0) do
	      reverse_swap_step l0 f1
	    done;
	    !f1

	  let reverse_swap_ranges_bounded f0 l0 f1 l1 =
	    (* Precondition: mutable_bounded_range f0 l0 *)
	    (* Precondition: mutable_bounded_range f1 l1 *)
	    let l0 = ref l0 in
	    let f1 = ref f1 in
	    while not (I0.equal f0 !l0 || I1.equal !f1 l1) do
	      reverse_swap_step l0 f1
	    done;
	    (!l0,!f1)

	  let reverse_swap_ranges_n l0 f1 n =
	    (* Precondition: mutable_counted_range (l0 - n) n *)
	    (* Precondition: mutable_counted_range f1 n *)
	    let l0 = ref l0 in
	    let f1 = ref f1 in
	    let n = ref n in
	    while Cnt.count_down n do
	      reverse_swap_step l0 f1
	    done;
	    (!l0,!f1)

	end

