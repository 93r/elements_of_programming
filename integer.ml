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

