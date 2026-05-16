module type LegacyIterator =
	sig
	  type t
	  type value_type
	  type difference_type
	  type reference
	  type pointer
	  type iteratory_category
	  val source : t -> value_type
	  val incr : t ref -> t ref
	end

module type LegacyInputIterator =
	sig
	  include LegacyIterator
	  val equal : t -> t -> bool
	  val not_equal : t -> t -> bool
	end
module type LegacyForwardIterator =
	sig
	  include LegacyInputIterator
	  val incr_post : t ref -> t ref
	end
module type LegacyBidirectionalIterator =
	sig
	  include LegacyForwardIterator
	  val decr : t ref -> t ref
	  val decr_post : t ref -> t ref
	end

