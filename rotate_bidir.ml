	  let rotate_bidirectional_nontrivial f m l =
	    (* Precondition: mutable_bounded_range f l && f < m < l *)
	    Rev.reverse_bidirectional f m;
	    Rev.reverse_bidirectional m l;
	    let (p_m0,p_m1) = SwapRev.reverse_swap_ranges_bounded m l f m in
	    Rev.reverse_bidirectional p_m1 p_m0;
	    if R.equal m p_m0 then p_m1 else p_m0

