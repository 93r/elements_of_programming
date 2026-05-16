open Iter

module Make (T : Iter.ElementType)
	(*: ForwardIterator*)
	= struct
	  module Element = T
	  type element_t = Element.t
	  module Distance = Iter.Distance
	  type distance_t = Distance.t

	  type t = { mutable l : element_t list }

	  let equal x y = x.l = y.l
	  let succ x = { l = List.tl x.l }
	  let source x = List.hd x.l
	  let sink x v = x.l <- v :: List.tl x.l
	  let advance f n =
	    let f = ref f in
	    let n = ref n in
	    while Distance.count_down n do
	      f := succ !f
	    done;
	    !f

	  let distance f l =
	    let f = ref f in
	    let n = ref (Distance.zero) in
	    while not (equal !f l) do
	      n := Distance.succ !n
	    done;
	    !n

	  let start l =
	    { l = l }
	  let stop (l : element_t list) =
	    { l = [] }

	end

