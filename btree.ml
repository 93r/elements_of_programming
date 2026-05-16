type 'a btree =
	| Empty
	| Node of 'a * 'a btree * 'a btree

let create = Empty
let empty = function | Empty -> true | _ -> false

let rec member x btree =
  match btree with
    | Empty -> false
    | Node (y,left,right) ->
      if x = y then true
      else if x < y
        then member x left
        else member x right

let rec insert x = function
    | Empty -> Node (x,Empty,Empty)
    | Node (y,left,right) ->
      if x <= y
      then Node (y,insert x left,right)
      else Node (y,left,insert x right)

let has_left_successor = function
    | Empty | Node (_,Empty,_) -> false
    | _ -> true

let has_right_successor = function
    | Empty | Node (_,_,Empty) -> false
    | _ -> true

let left_successor = function
    | Node (_,l,_) -> l
    | _ -> failwith "No left successor"

let right_successor = function
    | Node (_,_,r) -> r
    | _ -> failwith "No right successor"

let zero = Empty

let rec find_if btree p =
    (* Precondition: tree btree *)
    if empty btree then zero
    else begin
      if p btree then btree
      else if has_left_successor btree
	then (
	  let btree_tmp = find_if (left_successor btree) p in
	  if not (empty btree_tmp) then btree_tmp
	  else if has_right_successor btree
	    then find_if (right_successor btree) p
	    else zero
	)
	else if has_right_successor btree
	  then find_if (right_successor btree) p
	  else zero

    end

let btree_test_int =
	create
	|> insert 0
	|> insert 5
	|> insert 2
	|> insert 7
	|> insert 4
	|> insert 5
	|> insert 99

let btree_test_string =
	create
	|> insert "a"
	|> insert "z"
	|> insert "x"
	|> insert "c"
	|> insert "b"
	|> insert "d"
	|> insert "f"

