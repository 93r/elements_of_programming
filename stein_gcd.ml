module type Arithmetic
	= sig
	  type t
	  val equal : t -> t -> bool
	  val compare : t -> t -> int
	  val add : t -> t -> t
	  val sub : t -> t -> t
	  val mul : t -> t -> t
	  val div : t -> t -> t
	  val rem : t -> t -> t
	  val zero : t
	  val one : t
	end

module Gcd
	= functor (N : Arithmetic) ->
	struct
	  exception A_is_zero
	  exception B_is_zero

	  let two = N.add N.one N.one
	  let even x = N.equal (N.rem x two) N.zero
	  let is_zero x = N.equal x N.zero

	  let swap a b =
	    let tmp = !a in
	    a := !b;
	    b := tmp

	  let stein_gcd_iterative a b =
	    let a = ref a in
	    let b = ref b in
	    let r = ref N.one in
	    if N.equal !b N.zero then b := !a;
	    if N.equal !a N.zero then a := !b;
	    while not (N.equal !a !b) do
	      if N.compare !b !a > 0
	      then (
	        swap a b
	      );
	      let a_even = even !a in
	      let b_even = even !b in
	      if a_even && b_even
	      then (
		a := N.div !a two;
		b := N.div !b two;
		r := N.mul !r two
	      )
	      else if not a_even && not b_even
	      then (
		let tmp = !b in
		b := N.sub (N.div !a two) (N.div !b two);
		a := tmp
	      )
	      else if a_even then a := N.div !a two
	      else (* b_even *) b := N.div !b two
	    done;
	    N.mul !a !r

	  let stein_gcd = stein_gcd_iterative
	end

(*
let even x = x mod 2 = 0
let odd x = not (even x)

let rec stein_gcd a b =
	match (a,b) with
	  | (0,_) | (_,0) -> a lor b
	  | (a,b) when even a && even b -> 2 * stein_gcd (a/2) (b/2)
	  | (a,b) when even a && odd b -> stein_gcd (a/2) b
	  | (a,b) when odd a && even b -> stein_gcd a (b/2)
	  | (a,b) when odd a && odd b -> stein_gcd ((a-b)/2) b
	  *)

(*module Gf = Gcd (Float)*)

