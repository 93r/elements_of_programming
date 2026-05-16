open Iter

module Make (T : Iter.ElementType)
(* : RandomAccessIterator *)
	=
	struct
	  module Element = T
	  module Distance = Iter.Distance

	  type element_t = Element.t
	  type distance_t = Distance.t
	  (* type distance_t = int *)
	  (*type t = { memory : element_t array; mutable i : int }*)
	  type t = { memory : element_t array; mutable i : Distance.t }

	  let equal x y = x.memory == y.memory && Distance.equal x.i y.i
	  let compare x y = Distance.compare x.i y.i
	  let succ x = { x with i = Distance.add x.i Distance.one }
	  let pred x = { x with i = Distance.sub x.i Distance.one }
	  let source x = x.memory.(x.i)
	  let sink x v = x.memory.(x.i) <- v
	  let distance f l = Distance.sub l.i f.i
	  let advance f n = { f with i = Distance.add f.i n }
	  let get f i = f.memory.(i)
	  let set f i v = f.memory.(i) <- v

	  let start a = { memory=a; i=0 }
	  let stop a = { memory=a; i=Array.length a }

	end

module MakeOutput (T : ElementType) =
	struct
	  type element_t = T.t
	  type t = { mutable memory : element_t array; mutable i : int }

	  let succ x = { x with i = x.i + 1 }
	  let sink x v =
	    if not (x.i < Array.length x.memory)
	    then (
	      x.memory <- Array.append x.memory (Array.make 5 T.zero);
	    );
	    x.memory.(x.i) <- v;
	    x.i <- x.i + 1
	end

(*
module A_i_i = Make (Int)

;;

let () =
	let a = [|1;2;3;4;5;6;7|] in
	let first = ref (A_i_i.start a) in
	let last = A_i_i.stop a in
	while not (A_i_i.equal !first last) do
	  Printf.printf "%d " (A_i_i.source !first);
	  first := A_i_i.succ !first
	done;
	print_newline ()
*)

