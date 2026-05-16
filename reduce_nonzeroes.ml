let reduce_nonzeroes f l op func z =
	(* Precondition: bounded_range f l *)
	(* Precondition: partially_associative op *)
	(* Precondition: (all x) of incf,exc l func x is defined *)
	let exception Ret_z in
	let f = ref f in
	try
	let x = ref (func !f) in
	do_while
	  (fun () ->
	    if !f == l then raise Ret_z;
	    f := successor !f
	  )
	  (fun () ->
	    if !x = z
	    then (x := func !f; true)
	    else false
	  );
	while !f <> l do
	  let y = func !f in
	  if y <> z then x := op !x y;
	  f := successor !f
	done;
	!x
	with
	  | Ret_z -> z

