open Ch06_new
open Array_iterator

module Ai_int = Array_iterator.Make (Int)
module RR = Ch06_new.ReadableRange (Ai_int)
module BidirIt = Ch06_new.BidirIt (Ai_int)

let () =
	let a = [|3;2;1;2;3|] in
	let b = [|1;2;3;4;5|] in
	let a_start = Ai_int.start a in
	let a_stop = Ai_int.stop a in
	let b_start = Ai_int.start b in
	let b_stop = Ai_int.stop b in
	print_string "start\n";
	RR.for_each a_start a_stop (fun x -> print_int x; print_newline ());
	if BidirIt.is_palindrome a_start a_stop then print_string "found palindrome in a\n";
	print_string "-------\n";
	RR.for_each b_start b_stop (fun x -> print_int x; print_newline ());
	if BidirIt.is_palindrome b_start b_stop then print_string "found palindrome in b\n";
	print_string "stop\n";

