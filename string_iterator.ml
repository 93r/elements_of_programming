open Iter

module String_iterator
	(*: RandomAccessIterator*)
	= struct
	  module type MYSTRING
	    = sig
	      include module type of struct include String end
	      val zero : t
	    end

	  module Element : MYSTRING
	    = struct
	      include String
	      let zero = ""
	    end

	  type element_t = Element.t
	  module Distance = Iter.Distance
	  type distance_t = Distance.t

	  type t = { s : element_t; mutable i : distance_t }
	  let equal x y = x.s == y.s && Distance.equal x.i y.i
	  let compare x y = Distance.compare x.i y.i
	  let succ x = { x with i = Distance.succ x.i }
	  let pred x = { x with i = Distance.pred x.i }
	  let source (x : t) = Element.sub x.s x.i 1
	  let sink x v = assert false
	  let advance f n =
	    let f = ref f in
	    let n = ref n in
	    while Distance.count_down n do
	      f := succ !f
	    done;
	    !f

	  let distance f l = Distance.sub l.i f.i
	  let get f i = Element.sub f.s i Distance.one
	  let set (f : t) (i : distance_t) v = assert false
	end

