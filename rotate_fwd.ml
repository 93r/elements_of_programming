	  let rotate_forward_step f m l =
	    (* Precondition: mutable_bounded_range f l && f < m < l *)
	    let c = m in
	    Swap.swap_step f c;
	    if R.equal !f !m then m := !c;
	    while not (R.equal !c l) do
	      Swap.swap_step f c;
	      if R.equal !f !m then m := !c;
	    done

	  let rotate_forward_nontrivial f m l =
	    (* Precondition: mutable_bounded_range f l && f < m < l *)
	    let f = ref f in
	    let m = ref m in
	    rotate_forward_step f m l;
	    let m_prime = !f in
	    while not (R.equal !m l) do
	      rotate_forward_step f m l
	    done;
	    m_prime

