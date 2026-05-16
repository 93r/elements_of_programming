let successor n = n + 1
let predecessor n = n - 1
let twice n = n + n
let half_nonnegative n = n / 2
let binary_scale_down_nonnegative n k =
	let two_power_k = int_of_float (2. ** (float_of_int k)) in
	n / two_power_k

let binary_scale_up_nonnegative n k =
	let two_power_k = int_of_float (2. ** (float_of_int k)) in
	two_power_k * n

let positive n = n > 0
let negative n = n < 0
let zero n = n = 0
let one n = n = 1
let even n = n mod 2 = 0
let odd n = not (even n)
