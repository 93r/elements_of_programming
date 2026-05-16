(* open Btree *)

type visit = | Pre | In | Post

module type BifurcateCoordinate =
	sig
	  type t
	  val empty : t -> bool
	  val has_left_successor : t -> bool
	  val has_right_successor : t -> bool
	  val left_successor : t -> t
	  val right_successor : t -> t
	  val source : t -> 'a
	  val zero : t
	end

module type BidirectionalBifurcateCoordinate =
	sig
	  include BifurcateCoordinate
	  val has_predecessor : t -> bool
	  val predecessor : t -> t
	end

module type WeightType =
	sig
	  type t
	  val zero : t
	  val one : t
	  val pred : t -> t
	  val succ : t -> t
	  val add : t -> t -> t
	  val sub : t -> t -> t
	  val mul : t -> t -> t
	  val div : t -> t -> t

	  val equal : t -> t -> bool
	  val compare : t -> t -> int
	  val min : t -> t -> t
	  val max : t -> t -> t
	  val rem : t -> t -> t
	end

module BiCo (C : BifurcateCoordinate) (N : WeightType) =
	struct
	  type t = C.t
	  type weigh_t = N.t

	  let rec weight_recursive c =
	    (* Precondition: tree c *)
	    if C.empty c
	    then N.zero
	    else begin
	      let l = ref N.zero in
	      let r = ref N.zero in
	      if C.has_left_successor c
	      then l := weight_recursive (C.left_successor c);
	      if C.has_right_successor c
	      then r := weight_recursive (C.right_successor c);
	      N.succ (N.add !l !r)
	    end

	  let rec height_recursive c =
	    (* Precondition: tree c *)
	    if C.empty c
	    then N.zero
	    else begin
	      let l = ref N.zero in
	      let r = ref N.zero in
	      if C.has_left_successor c
	      then l := height_recursive (C.left_successor c);
	      if C.has_right_successor c
	      then r := height_recursive (C.right_successor c);
	      N.succ (N.max !l !r)
	    end

	  let rec traverse_nonempty c proc =
	    (* Precondition: tree c && not (empty c) *)
	    proc Pre c;
	    if C.has_left_successor c
	    then traverse_nonempty (C.left_successor c) proc;
	    proc In c;
	    if C.has_right_successor c
	    then traverse_nonempty (C.right_successor c) proc;
	    proc Post c;
	    ()

	end

module BidirBiCo (C : BidirectionalBifurcateCoordinate) (N : WeightType) =
	struct
	  let is_left_successor j =
	    (* Precondition: has_predecessor j *)
	    let i = C.predecessor j in
	    C.has_left_successor i && C.left_successor i = j

	  let is_right_successor j =
	    (* Precondition: has_predecessor j *)
	    let i = C.predecessor j in
	    C.has_right_successor i && C.right_successor i = j

(* Ex. 7.1 *)

	  let traverse_step v c =
	    (* Precondition: has_predecessor c || v <> Post *)
	    match !v with
	      | Pre ->
		if C.has_left_successor !c
		then ( c := C.left_successor !c; N.one )
		else ( v := In; N.zero )
	      | In ->
		if C.has_right_successor !c
		then ( v := Pre; c := C.right_successor !c; N.one )
		else ( v := Post; N.zero )
	      | Post ->
		if is_left_successor !c
		then v := In;
		c := C.predecessor !c; (N.sub N.zero N.one)

	  let reachable x y =
	    (* Precondition: tree x *)
	    let exception Empty_x in
	    let exception Equal_x_y in
	    try
	    if C.empty x then raise Empty_x;
	    let root = x in
	    let v = ref Pre in
	    let x = ref x in
	    if !x = y then raise Equal_x_y;
	    ignore (traverse_step v x);
	    while !x <> root || !v <> Post do
	      if !x = y then raise Equal_x_y;
	      ignore (traverse_step v x)
	    done;
	    false
	    with
	      | Empty_x -> false
	      | Equal_x_y -> true

	  let weight c =
	    (* Precondition: tree c *)
	    if C.empty c then N.zero
	    else begin
	      let root = c in
	      let v = ref Pre in
	      let n = ref N.one in (* Invariant: n is count of Pre visits so far *)
	      let c = ref c in
	      ignore (traverse_step v c);
	      if !v = Pre then n := N.succ !n;
	      while !c <> root || !v <> Post do
	        ignore (traverse_step v c);
	        if !v = Pre then n := N.succ !n
	      done;
	      !n
	    end

(* Ex. 7.2 *)

	  let height c =
	    (* Precondition: tree c *)
	    if C.empty c then N.zero
	    else begin
	      let root = c in
	      let v = ref Pre in
	      let c = ref c in
	      let n = ref N.one in (* Invariant: n is max of height of Pre visits so far *)
	      let m = ref N.one in (* Invariant: m is height of current Pre visit *)
	      m := (N.add (N.add (N.sub !m N.one) (traverse_step v c)) N.one);
	      n := N.max !n !m;
	      while !c <> root || !v <> Post do
	        m := (N.add (N.add (N.sub !m N.one) (traverse_step v c)) N.one);
	        n := N.max !n !m
	      done;
	      !n
	    end

	  let traverse c proc =
	    (* Precondition: tree c *)
	    if not (C.empty c)
	    then begin
	      let root = c in
	      let v = ref Pre in
	      let c = ref c in
	      proc Pre !c;
	      ignore (traverse_step v c);
	      proc !v !c;
	      while !c <> root || !v <> Post do
	        ignore (traverse_step v c);
	        proc !v !c
	      done
	      (*; proc*)
	    end

(* Ex. 7.3 *)

(* Proj. 7.1 *)
	  let for_each c proc =
	    (* Precondition: tree c *)
	    traverse c proc

	  let rec find_if c p =
	    (* Precondition: tree c *)
	    if C.empty c then C.zero
	    else begin
	      if p c then c
	      else if C.has_left_successor c
		then (
		  let d = find_if (C.left_successor c) p in
		  if not (C.empty d) then d
		  else if C.has_right_successor c
		    then find_if (C.right_successor c) p
		    else C.zero
		)
		else if C.has_right_successor c
		  then find_if (C.right_successor c) p
		  else C.zero
	    end

	  let find c x = find_if c (fun y -> x=C.source y)

	  let count_if c p =
	    let n = ref N.zero in
	    for_each c (fun _ x -> if p x then n := N.succ !n);
	    !n

	  let count c x = count_if c (fun y -> x=C.source y)

	  let reduce_nonempty c op func =
	    (* Precondition: tree c *)
	    (* Precondition: partially_associative op *)
	    (* Precondition: forall x elem (tree c) func is defined *)
	    let r = ref (func c) in
	    if C.has_left_successor c
	    then for_each (C.left_successor c) (fun _ x -> r := op !r (func x));
	    if C.has_right_successor c
	    then for_each (C.right_successor c) (fun _ x -> r := op !r (func x));
	    !r

	  let reduce c op func z =
	    (* Precondition: tree c *)
	    (* Precondition: partially_associative op *)
	    (* Precondition: forall x elem (tree c) func is defined *)
	    if C.empty c then z
	    else reduce_nonempty c op func

(* Proj. 7.1 *)

(* Proj. 7.2 *)
	end

module BiCoIsomorph (C0 : BifurcateCoordinate) (C1 : BifurcateCoordinate) =
	struct
	  let rec bifurcate_isomorphic_nonempty c0 c1 =
	    (* Precondition: tree c0 && tree c1 && not (empty c0) && not (empty c1) *)
	    let exception Ret_false in
	    try
	    if C0.has_left_successor c0
	    then (
	      if C1.has_left_successor c1
	      then (
		if not (bifurcate_isomorphic_nonempty (C0.left_successor c0) (C1.left_successor c1))
		then raise Ret_false;
	      ) else raise Ret_false;
	    )
	    else if C1.has_left_successor c1 then raise Ret_false;
	    if C0.has_right_successor c0
	    then (
	      if C1.has_right_successor c1
	      then (
		if not (bifurcate_isomorphic_nonempty (C0.right_successor c0) (C1.right_successor c1))
		then raise Ret_false;
	      ) else raise Ret_false;
	    )
	    else if C1.has_right_successor c1 then raise Ret_false;
	    true
	    with Ret_false -> false

	  let rec bifurcate_equivalent_nonempty c0 c1 r =
	    (* Precondition: readable_tree c0 && readable_tree c1 *)
	    (* Precondition: not (empty c0) && not (empty c1) *)
	    (* Precondition: equivalence r *)
	    let exception Ret_false in
	    try
	    if not (r (C0.source c0) (C1.source c1)) then raise Ret_false;
	    if C0.has_left_successor c0
	    then (
	      if C1.has_left_successor c1
	      then (
		if not (bifurcate_equivalent_nonempty (C0.left_successor c0) (C1.left_successor c1) r)
		then raise Ret_false;
	      )
	      else raise Ret_false
	    ) else if C1.has_left_successor c1 then raise Ret_false;
	    if C0.has_right_successor c0
	    then (
	      if C1.has_right_successor c1
	      then (
		if not (bifurcate_equivalent_nonempty (C0.right_successor c0) (C1.right_successor c1) r)
		then raise Ret_false;
	      )
	      else raise Ret_false
	    ) else if C1.has_right_successor c1 then raise Ret_false;
	    true
	    with Ret_false -> false
	end

module BidirBiCoIsomorph (C0 : BidirectionalBifurcateCoordinate) (C1 : BidirectionalBifurcateCoordinate) =
	struct
	  module BidirBiCo_C0 = BidirBiCo (C0) (Int)
	  module BidirBiCo_C1 = BidirBiCo (C1) (Int)

	  let bifurcate_isomorph c0 c1 =
	    (* Precondition: tree c0 && tree c1 *)
	    let exception Ret_bool of bool in
	    try
	    if C0.empty c0 then raise (Ret_bool (C1.empty c1));
	    if C1.empty c1 then raise (Ret_bool false);
	    let root0 = c0 in
	    let v0 = ref Pre in
	    let v1 = ref Pre in
	    let c0 = ref c0 in
	    let c1 = ref c1 in
	    while true do
	      ignore (BidirBiCo_C0.traverse_step v0 c0);
	      ignore (BidirBiCo_C1.traverse_step v1 c1);
	      if !v0 <> !v1 then raise (Ret_bool false);
	      if !c0 = root0 && !v0 = Post then raise (Ret_bool true)
	    done;
	    assert false
	    with Ret_bool x -> x

	  let bifurcate_equivalent c0 c1 r =
	    (* Precondition: readable_tree c0 && readable_tree c1 *)
	    (* Precondition: equivalence r *)
	    let exception Ret_bool of bool in
	    try
	    if C0.empty c0 then raise (Ret_bool (C1.empty c1));
	    if C1.empty c1 then raise (Ret_bool false);
	    let root0 = c0 in
	    let v0 = ref Pre in
	    let v1 = ref Pre in
	    let c0 = ref c0 in
	    let c1 = ref c1 in
	    while true do
	      if !v0 = Pre && not (r (C0.source !c0) (C1.source !c1))
	      then raise (Ret_bool false);
	      ignore (BidirBiCo_C0.traverse_step v0 c0);
	      ignore (BidirBiCo_C1.traverse_step v1 c1);
	      if !v0 <> !v1 then raise (Ret_bool false);
	      if !c0 = root0 && !v0 = Post then raise (Ret_bool true)
	    done;
	    assert false
	    with Ret_bool x -> x

(* Ex. 7.4 *)
(* Ex. 7.5 *)
(* Ex. 7.6 *)

	  let bifurcate_compare c0 c1 r =
	    (* Precondition: readable_tree c0 && readable_tree c1 && weak_ordering r *)
	    let exception Ret_bool of bool in
	    try
	    if C1.empty c1 then raise (Ret_bool false);
	    if C0.empty c0 then raise (Ret_bool true);
	    let root0 = c0 in
	    let v0 = ref Pre in
	    let v1 = ref Pre in
	    let c0 = ref c0 in
	    let c1 = ref c1 in
	    while true do
	      if !v0 = Pre
	      then (
		if r (C0.source !c0) (C1.source !c1) then raise (Ret_bool true);
		if r (C1.source !c1) (C0.source !c0) then raise (Ret_bool false)
	      );
	      ignore (BidirBiCo_C0.traverse_step v0 c0);
	      ignore (BidirBiCo_C1.traverse_step v1 c1);
	      if !v0 <> !v1 then raise (Ret_bool (!v0 > !v1));
	      if !c0 = root0 && !v0 = Post then raise (Ret_bool false)
	    done;
	    assert false
	    with Ret_bool x -> x
	end

(* module BiCo_Btree_Int = BiCo (Btree.Make (Int)) (Int) *)

