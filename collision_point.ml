let collision_point x f p =
	if not (p x)
	then x
	else
	let slow = ref x in
	let fast = ref (f x) in
	try
	while !fast <> !slow do
	  slow := f !slow;
	  if not (p !fast) then raise Exit;
	  fast := f !fast;
	  if not (p !fast) then raise Exit;
	  fast := f !fast
	done;
	!fast
	with Exit -> !fast

