open Iter

module StringChar_iterator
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

	  type element_t = char
	  module Distance = Iter.Distance
	  type distance_t = Distance.t

	  type t = { s : Element.t; mutable i : distance_t }
	  let equal x y = x.s == y.s && Distance.equal x.i y.i
	  let compare x y = Distance.compare x.i y.i
	  let succ x = { x with i = Distance.succ x.i }
	  let pred x = { x with i = Distance.pred x.i }
	  let source x : element_t = Element.get x.s x.i
	  let sink x v = assert false
	  let advance f n =
	    let f = ref f in
	    let n = ref n in
	    while Distance.count_down n do
	      f := succ !f
	    done;
	    !f

	  let distance f l = Distance.sub l.i f.i
	  let get f i : element_t = Element.get f.s (Distance.add f.i i)
	  let set (f : t) (i : distance_t) v = assert false
	end

