module type SemiRegular = sig type t end
module type Regular =
	sig
	  include SemiRegular
	  val equal : t -> t -> bool
	end
module type AdditiveSemigroup =
	sig
	  include Regular
	  val ( + ) : t -> t -> t
	end
module type MultiplicativeSemigroup =
	sig
	  include Regular
	  val ( * ) : t -> t -> t
	end
module type AdditiveMonoid =
	sig
	  include AdditiveSemigroup
	  val zero : unit -> t
	  val identity : unit -> t
	end
module type MultiplicativeMonoid =
	sig
	  include MultiplicativeSemigroup
	  val one : unit -> t
	  val identity : unit -> t
	end
module type AdditiveGroup =
	sig
	  include AdditiveMonoid
	  val neg : t -> t
	  val sub : t * t -> t (* !!! *)
	end

