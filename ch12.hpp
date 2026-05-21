#ifndef CH12_HPP
#define CH12_HPP

template<int k, typename T>
	requires (0 < k)
	  && (k <= std::numeric_limits<int>::max() / sizeof(T))
	  && std::regular<T>
struct array_k
{

// Ex. 12.5

	T a[k];
	T& operator[](int i)
	{
	  // Precondition: 0 <= i < k
	  return a[i];
	}
};

template<typename W>
concept Linearizable =
	std::regular<W>
	&& Iterator<typename W::iterator_type>
	&& std::regular<typename W::value_type>
	&& std::integral<typename W::size_type>
	&& requires(W x, typename W::size_type i) {
	  { begin(x) } -> std::same_as<typename W::iterator_type>;
	  { end(x) } -> std::same_as<typename W::iterator_type>;
	  { size(x) } -> std::same_as<typename W::size_type>;
	  { size(x) == end(x) - begin(x) };
	  { empty(x) } -> std::same_as<bool>;
	  { empty(x) && begin(x) == end(x) };
	  { x[i] } -> std::same_as<typename W::value_type&>;
	  { deref(begin(x) + i) } -> std::same_as<typename W::value_type&>;
	};

template<typename I>
	requires Readable<I> && Iterator<I>
struct bounded_range {
	I f;
	I l;
	bounded_range() { }
	bounded_range(const I& f, const I& l) : f{f}, l{l} { }
	const typename I::value_type& operator[](int i)
	{
	  // Precondition: 0 <= i < l - f
	  return source(f + i);
	}
};

template<typename I>
	requires Readable<I> && Iterator<I>
struct less< bounded_range<I> >
{
	bool operator()(
	  const bounded_range<I>& x,
	  const bounded_range<I>& y)
	{
	  less<I> less_I;
	  return less_I(begin(x), begin(y))
	    || ( !less_I(begin(y), begin(x))
		 && less_I(end(x), end(y)));
	}
};

template<typename S>
concept Sequence =
	Linearizable<S>
	&& requires(S s, S s_prime) {
	  {
	    s == s_prime
	    && lexicographical_equal(
	      begin(s), end(s),
	      begin(s_prime), end(s_prime)
	    )
	  };
	  {
	    s < s_prime
	    && lexicographical_less(
	      begin(s), end(s),
	      begin(s_prime), end(s_prime)
	    )
	  };
	};

// Ex. 12.6
// Ex. 12.7
// Proj. 12.1
// Ex. 12.8
// Proj. 12.2
// Proj. 12.3
// Ex. 12.9
// Proj. 12.1

template<typename T>
	requires std::regular<T>
void swap_basic(T& x, T& y)
{
	T tmp = x;
	x = y;
	y = tmp;
}

template<typename T>
	requires std::regular<T>
typename T::underlying_type&
underlying_ref(T& x)
{
	return reinterpret_cast<typename T::underlying_type&>(x);
}

template<typename T>
	requires std::regular<T>
void swap(T& x, T& y)
{
	// could be accomplished with:
	// swap_basic(underlying_ref(x), underlying_ref(y));
	typename T::underlying_type tmp = underlying_ref(x);
	underlying_ref(x) = underlying_ref(y);
	underlying_ref(y) = tmp; 
}

// Ex. 12.9
template<typename I>
	requires Mutable<I> && Iterator<I>
struct underlying_iterator
{
};
// Ex. 12.9 -- end

#endif

