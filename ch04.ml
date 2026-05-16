let select_0_2 a b r =
	(* Precondition: weak_ordering(r) *)
	if r b a
	then b
	else a

let select_1_2 a b r =
	(* Precondition: weak_ordering(r) *)
	if r b a
	then a
	else b

let select_0_3 a b c r =
	select_0_2 (select_0_2 a b r) c r

let select_2_3 a b c r =
	select_1_2 (select_1_2 a b r) c r

let select_1_3_ab a b c r =
	if not (r c b)
	then b (* a, b, c are sorted *)
	else select_1_2 a c r (* b is not the median *)

let select_1_4_ab_cd a b c d r =
	if r c a
	then select_0_2 a d r
	else select_0_2 b c r

let select_1_4_ab a b c d r =
	if r d c
	then select_1_4_ab_cd a b d c r
	else select_1_4_ab_cd a b c d r

let select_1_4 a b c d r =
	if r b a
	then select_1_4_ab b a c d r
	else select_1_4_ab a b c d r

(* Ex. 4.4 *)
let select_2_4 a b c d r =
	if r c a
	then select_1_4_ab c b a d r
	else select_1_4_ab a b c d r

