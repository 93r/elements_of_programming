open Ch06_new
open List_iterator

module Li_int = List_iterator.Make (Int)
module RR = Ch06_new.ReadableRange (Li_int)
module BidirIt = Ch06_new.BidirIt (Li_int)

let () =
	let a = [3;2;1;2;3] in
	let b = [1;2;3;4;5] in
	let a_start = Li_int.start a in
	let a_stop = Li_int.stop a in
	let b_start = Li_int.start b in
	let b_stop = Li_int.stop b in
	print_string "start\n";
	RR.for_each a_start a_stop (fun x -> print_int x; print_newline ());
	if BidirIt.is_palindrome a_start a_stop then print_string "found palindrome in a\n";
	print_string "-------\n";
	RR.for_each b_start b_stop (fun x -> print_int x; print_newline ());
	print_string "checking for palindrome"; print_newline();
	if BidirIt.is_palindrome b_start b_stop then print_string "found palindrome in b\n";
	print_string "stop\n";

