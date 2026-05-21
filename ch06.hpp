#ifndef CH06_HPP
#define CH06_HPP

template<typename T>
concept Readable =
	std::semiregular<T>
	&& requires(T x) {
	  typename T::value_type;
	  std::semiregular<typename T::value_type>;
	  { source(x) } -> std::same_as<typename T::value_type>;
	};

template<typename T>
concept Iterator =
	std::regular<T>
	&& requires(T x) {
	  typename T::distance_type;
	  { successor(x) } -> std::same_as<T>;
	  // { successor(x) is not necessarily regular
	};

template<typename I>
	requires Iterator<I>
void increment(I& x)
{
	// Precondition: successor(x) is defined
	x = successor(x);
}

template<typename P>
concept CountingUnaryPredicate =
	UnaryPredicate<P>
	&& requires(P p, const domain_t<P>& x) {
	  typename P::distance_type;
	  { p(x) } -> std::same_as<bool>;
	  { p.n } -> std::same_as<typename P::distance_type>;
	};

template<typename T>
concept ForwardIterator =
	Iterator<T>
	&& std::is_copy_constructible_v<T>
	&& requires(T x) {
	  { successor(x) } -> std::same_as<T>;
	};

template<typename T>
concept IndexedIterator =
	ForwardIterator<T>
	&& requires(T f, T l, typename T::distance_type n) {
	  { f + n } -> std::same_as<T>;
	  { l - f } -> std::same_as<typename T::distance_type>;
	  //{ f + n } takes constant time;
	  //{ l - f } takes constant time;
	};

template<typename T>
concept BidirectionalIterator =
	ForwardIterator<T>
	&& requires(T f) {
	  { predecessor(f) } -> std::same_as<T>;
	  { predecessor(successor(f)) == f };
	  { successor(predecessor(f)) == f };
	  //{ predecessor(f) } takes constant time;
	};

template<BidirectionalIterator I>
I operator-(I l, typename I::distance_type n)
{
	// Precondition: n >= 0 && exists (f elem I) weak_range(f, n) && l == f + n
	while (!zero(n)) {
	  n = predecessor(n);
	  l = predecessor(l);
	}
	return l;
}

template<typename T>
concept RandomAccessIterator =
	IndexedIterator<T>
	&& BidirectionalIterator<T>
	&& TotallyOrdered<T>
	&& requires(T f, T l, typename T::distance_type n) {
	  { f + n } -> std::same_as<T>;
	  { f - n } -> std::same_as<T>;
	  { l - f } -> std::same_as<typename T::distance_type>;
	  //{ f < l } takes constant time;
	  //{ f - n } takes constant time;
	};

#endif

