open Ch07

let do_while f p =
	f ();
	while p () do f () done

module type ForwardIterator =
	sig
	  type t
	  (* module Distance : DistanceType - here? *)
	  val equal : t -> t -> bool
	  val succ : t -> t
	  val source : t -> 'a
	  val sink : t -> 'a -> unit
	end

module FwdIt (I : ForwardIterator) =
	struct
	  type t = I.t
	  type linker_to = { t : t ref; f : t ref }

	  let advance_tail t f =
	    (* Precondition: succ f is defined *)
	    t := !f;
	    f := I.succ !f

	  let set_link lt = (fun t f -> lt.t := !t; lt.f := !f)
	  let linker_to_tail_call sl =
	    (fun t f ->
	      (* sl.t := !t; sl.f := !f; *)
	      (set_link sl) t f;
	      advance_tail t f)

	  let linker_to_head_call sl =
	    (fun h f ->
	      let tmp = ref (I.succ !f) in
	      (set_link sl) f h;
	      h := !f;
	      f := !tmp)

	  let find_last f l =
	    (* Precondition: bounded_range f l && f <> l *)
	    let t = ref f in
	    let f = ref f in
	    advance_tail t f;
	    while I.equal !f l do
	      advance_tail t f
	    done;
	    !t

	  let split_linked f l p sl =
	    (* Precondition: bounded_range f l *)
	    let link_to_tail = linker_to_tail_call sl in
	    let h0 = ref l in let t0 = ref l in
	    let h1 = ref l in let t1 = ref l in
	    let f = ref f in
	    let rec s0 () =
	      if I.equal !f l then s4 ()
	      else if p !f then ( h1 := !f; advance_tail t1 f; s3 () )
	      else ( advance_tail t0 f; s0 () )
	    and s1 () =
	      if I.equal !f l then s4 ()
	      else if p !f then ( advance_tail t1 f; s1 () )
	      else ( h0 := !f; advance_tail t0 f; s2 () )
	    and s2 () =
	      if I.equal !f l then s4 ()
	      else if p !f then ( link_to_tail t1 f; s3 () )
	      else ( advance_tail t0 f; s2 () )
	    and s3 () =
	      if I.equal !f l then s4 ()
	      else if p !f then ( advance_tail t1 f; s3 () )
	      else ( link_to_tail t0 f; s2 () )
	    and s4 () = ((!h0,!t0),(!h1,!t1))
	    in
	    if I.equal !f l then s4 ()
	    else if p !f then ( h1 := !f; advance_tail t1 f; s1 () )
	    else ( h0 := !f; advance_tail t0 f; s0 () )

(* Ex. 8.1 *)

	  let combine_linked_nonempty f0 l0 f1 l1 r sl =
	    (* Precondition: bounded_range f0 l0 && bounded_range f1 l1 *)
	    (* Precondition: f0 <> l0 && f1 <> l1 && disjoint f0 l0 f1 l1 *)
	    let link_to_tail = linker_to_tail_call sl in
	    let h = ref l0 in let t = ref l0 in
	    let f0 = ref f0 in let f1 = ref f1 in
	    let rec s0 () =
	      if I.equal !f0 l0 then s2 ()
	      else if r !f1 !f0 then ( link_to_tail t f1; s1 () )
	      else ( advance_tail t f0; s0 () )
	    and s1 () =
	      if I.equal !f1 l1 then s3 ()
	      else if r !f1 !f0 then ( advance_tail t f1; s1 () )
	      else ( link_to_tail t f0; s0 () )
	    and s2 () =
	      (* sl t f1; *) (* ??? let set_link *)
	      (!h,!t,l1)
	    and s3 () =
	      (* sl t f0; *) (* ??? let set_link *)
	      (!h,!t,l0)
	    in
	    if r !f1 !f0 then ( h := !f1; advance_tail t f1; s1 () )
	    else ( h := !f0; advance_tail t f0; s0 () )

(* Ex. 8.2 *)

	  let reverse_append f l h sl =
	    (* Precondition: bounded_range f l && not (elem h (inc f) (exc l)) *)
	    let link_to_head = linker_to_head_call sl in
	    let f = ref f in
	    let h = ref h in
	    while not (I.equal !f l) do
	      link_to_head h f
	    done;
	    !h

	  let predicate_source p = fun i : bool -> p (I.source i)
	  let relation_source r = fun i0 i1 : bool -> r (I.source i0) (I.source i1)

	  let partition_linked f l p sl =
	    split_linked f l (predicate_source p) sl

	  let merge_linked_nonempty f0 l0 f1 l1 r sl =
	    (* Precondition: f0 <> l0 && f1 <> l1 *)
	    (* Precondition: increasing_range f0 l0 r *)
	    (* Precondition: increasing_range f1 l1 r *)
	    let rs = relation_source r in
	    let (t_m0,t_m1,t_m2) = combine_linked_nonempty f0 l0 f1 l1 rs sl in
	    let fl = ref (find_last t_m1 t_m2) in
	    let l1 = ref l1 in
	    (set_link sl) fl l1;
	    (t_m0,!l1)

	  let rec sort_linked_nonempty_n f n r sl =
	    (* Precondition: counted_range f n && n > 0 && weak_ordering r *)
	    if n = 1 then (f,I.succ f)
	    else begin
	      let h = n/2 in
	      let (p0_m0,p0_m1) = sort_linked_nonempty_n f h r sl in
	      let (p1_m0,p1_m1) = sort_linked_nonempty_n p0_m1 (n-h) r sl in
	      merge_linked_nonempty p0_m0 p0_m1 p1_m0 p1_m1 r sl
	    end

(* Ex. 8.3 *)
(* Ex. 8.4 *)

	end

module type LinkedBifurcateCoordinate =
	sig
	  include BifurcateCoordinate
	  val set_left_successor : t ref * t ref -> unit
	  val set_right_successor : t ref * t ref -> unit
	end

module type EmptyLinkedBifurcateCoordinate =
	sig
	  include LinkedBifurcateCoordinate
	end

module EmptyLnkBiCo (C : EmptyLinkedBifurcateCoordinate) =
	struct
	  type t = C.t

	  let tree_rotate curr prev =
	    (* Precondition: not (empty curr) *)
	    let tmp = C.left_successor !curr in
	    let curr_right_succ = ref (C.right_successor !curr) in
	    C.set_left_successor (curr,curr_right_succ);
	    C.set_right_successor (curr,prev);
	    if C.empty tmp then prev := tmp
	    else ( prev := !curr; curr := tmp )

	  let traverse_rotating c proc =
	    (* Precondition: tree c *)
	    if not (C.empty c)
	    then begin
	      let curr = ref c in
	      let prev = ref c in (* maybe a different value for init needed *)
	      do_while
	        (fun () -> proc curr; tree_rotate curr prev)
		(fun () -> !curr <> c)
		;
	      do_while
		(fun () -> proc curr; tree_rotate curr prev)
		(fun () -> !curr <> c)
		;
	      proc curr;
	      tree_rotate curr prev
	    end
	    (*; proc*)

(* Ex. 8.5 *)

	  let counter n = (fun _ -> n := !n + 1)
	  let weight_rotating c =
	    (* Precondition: tree c *)
	    let n = ref 0 in
	    traverse_rotating c (counter n);
	    !n / 3

	  let phased_applicator period phase n proc =
	    (* Invariant: n,phase elem (inc 0) (exc period) *)
	    (fun x ->
	      if n = phase then proc x
	      else ( incr n; if n = period then n := 0; ))

	  let traverse_phased_rotating c phase proc =
	    (* Precondition: tree c && 0 <= phase < 3 *)
	    let period = ref 3 in
	    let phase = ref phase in
	    let n = ref 0 in
	    let applicator = phased_applicator period phase n proc in
	    traverse_rotating c applicator

(* Proj. 8.1 *)

	end

