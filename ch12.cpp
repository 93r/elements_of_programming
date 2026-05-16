#include <concepts>
#include <limits>

#include "ch01.hpp"
#include "ch02.hpp"
#include "ch03.hpp"
#include "ch04.hpp"
#include "ch05.hpp"
#include "ch06.hpp"
#include "ch07.hpp"
#include "ch08.hpp"
#include "ch09.hpp"
#include "ch10.hpp"
#include "ch11.hpp"
#include "ch12.hpp"

template<typename T0, typename T1>
	requires std::regular<T0> && std::regular<T1>
bool operator==(const pair<T0, T1>& x, const pair<T0, T1>& y)
{
	return x.m0 == y.m0 && x.m1 == y.m1;
}

template<typename T0, typename T1>
	requires TotallyOrdered<T0> && TotallyOrdered<T1>
bool operator<(const pair<T0, T1>& x, const pair<T0, T1>& y)
{
	return x.m0 < y.m0 || (!(y.m0 < x.m0) && x.m1 < y.m1);
}

// Ex. 12.1
// Ex. 12.2

template<int k, typename T>
	requires std::regular<T>
//pointer<T>
T*
begin(array_k<k, T>& x)
{
	return addressof(x.a[0]);
}

template<int k, typename T>
	requires std::regular<T>
//pointer<T>
T*
end(array_k<k, T>& x)
{
	return addressof(x.a[k]);
}

template<int k, typename T>
	requires std::regular<T>
bool operator==(const array_k<k, T>& x, const array_k<k, T>& y)
{
	return lexicographical_equal(begin(x), end(x),
	  begin(y), end(y));
}

template<int k, typename T>
	requires std::regular<T>
bool operator<(const array_k<k, T>& x, const array_k<k, T>& y)
{
	return lexicographical_less(begin(x), end(x),
	  begin(y), end(y));
}

// Ex. 12.3
// Ex. 12.4

template<int k, typename T>
	requires std::regular<T>
int size(const array_k<k, T>& x)
{
	return k;
}

template<int k, typename T>
	requires std::regular<T>
bool empty(const array_k<k, T>& x)
{
	return false;
}

template<typename I>
	requires Readable<I> && Iterator<I>
I begin(const bounded_range<I>& x) { return x.f; }

template<typename I>
	requires Readable<I> && Iterator<I>
I end(const bounded_range<I>& x) { return x.l; }

template<typename I>
	requires Readable<I> && Iterator<I>
typename I::size_type size(const bounded_range<I>& x)
{
	return end(x) - begin(x);
}

template<typename I>
	requires Readable<I> && Iterator<I>
bool empty(const bounded_range<I>& x)
{
	return begin(x) == end(x);
}

template<typename I>
	requires Readable<I> && Iterator<I>
bool operator==(const bounded_range<I>& x, const bounded_range<I>& y)
{
	return begin(x) == begin(y) && end(x) == end(y);
}

template<typename I>
	requires Mutable<I> && ForwardIterator<I>
void reverse_n_with_temporary_buffer(I f, typename I::distance_type n)
{
	// Precondition: mutable_counted_range(f, n)
	typedef typename I::value_type I_value_t;
	// requires Ex. 12.9 to compile
	temporary_buffer<typename I_value_t::underlying_type> b {n};
	reverse_n_adaptive(underlying_iterator<I> {f}, n,
	  begin(b), size(b));
}

// Proj. 12.5

