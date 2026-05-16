module type ElementType =
	sig
	  type t
	  val equal : t -> t -> bool
	  val compare : t -> t -> int
	  val zero : t
	end

module Distance
	(*
	: sig
	  type t
	  val equal : t -> t -> bool
	  val compare : t -> t -> int
	  val succ : t -> t
	  val pred : t -> t
	  val zero : t
	  val one : t
	  val half_nonnegative : t -> t
	  val twice : t -> t
	  val add : t -> t -> t
	  val sub : t -> t -> t
	  val neg : t -> t
	  val gcd : t -> t -> t
	end
	*)
	= struct
	  type t = Int.t

	  let equal = Int.equal
	  let compare = Int.compare
	  let succ = Int.succ
	  let pred = Int.pred
	  let zero = Int.zero
	  let one = Int.one
	  let half_nonnegative x = x / 2
	  let twice x = x + x
	  let add = Int.add
	  let sub = Int.sub
	  let neg = Int.neg
	  let subtractive_gcd a b =
	    assert (a >= 0 && b >= 0 && not (a = 0 && b = 0));
	    let exception Ret_a in
	    let exception Ret_b in
	    let (a,b) = (ref a,ref b) in
	    try
	    while true do
	      if !b = Int.zero then raise (Ret_a);
	      while !b <= !a do a := !a - !b done;
	      if !a = Int.zero then raise (Ret_b);
	      while !a <= !b do b := !b - !a done
	    done
	    ; assert false
	    with
	      | Ret_a -> !a
	      | Ret_b -> !b

	  let gcd = subtractive_gcd

	  let is_zero x = Int.equal x Int.zero
	  let is_not_zero x = not (is_zero x)

	  let count_down n =
	    (* Precondition: n >= 0 *)
	    if is_zero !n then false
	    else begin
	      n := Int.pred !n;
	      true
	    end

	  let count_to_zero n =
	    if is_zero !n then false
	    else begin
	      let move =
	        if Int.compare !n Int.zero < 0
	        then Int.succ
	        else Int.pred
	      in
	      n := move !n;
	      true
	    end

	end

module type ForwardIterator =
	sig
	  type t
	  module Distance :
	    sig
	      type t
	      val equal : t -> t -> bool
	      val compare : t -> t -> int
	      val succ : t -> t
	      val pred : t -> t
	      val zero : t
	      val one : t
	      val half_nonnegative : t -> t
	      val twice : t -> t
	      val add : t -> t -> t
	      val sub : t -> t -> t
	      val neg : t -> t
	      val gcd : t -> t -> t
	      val is_zero : t -> bool
	      val is_not_zero : t -> bool
	      val count_down : t ref -> bool
	      val count_to_zero : t ref -> bool
	    end
	  type distance_t = Distance.t
	  module Element :
	    sig
	      type t
	      val equal : t -> t -> bool
	      val compare : t -> t -> int
	      val zero : t
	    end
	  type element_t = Element.t
	  val equal : t -> t -> bool
	  val succ : t -> t
	  val source : t -> element_t
	  val sink : t -> element_t -> unit
	  (*
	  val source : t -> Element.t
	  val sink : t -> Element.t -> unit
	  *)
	  (*
	  val source : t -> 'a
	  val sink : t -> 'a -> unit
	  *)
	  val advance : t -> distance_t -> t
	  val distance : t -> t -> distance_t
	  (*
	  val advance : t -> Distance.t -> t
	  val distance : t -> t -> Distance.t
	  *)
	end

module type BidirectionalIterator =
	sig
	  include ForwardIterator
	  val pred : t -> t
	end

module type RandomAccessIterator =
	sig
	  include BidirectionalIterator
	  val compare : t -> t -> int
	  val get : t -> distance_t -> element_t
	  val set : t -> distance_t -> element_t -> unit
	end

