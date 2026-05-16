#include <cassert>
#include <concepts>

#include "ch01.hpp"
#include "ch02.hpp"
#include "ch03.hpp"
#include "ch04.hpp"
#include "ch06.hpp"
#include "ch09.hpp"
#include "ch10.hpp"

// Ex. 10.1
// Ex. 10.2

template<typename I, typename F>
	requires Mutable<I> && Transformation<F>
	  && std::is_same_v<I, domain_t<F>>
void cycle_to(I i, F f)
{
	// Precondition: The orbit of i under f is circular
	// Precondition: for_all n elem N deref(f^n(i)) is defined
	I k = f(i);
	while (k != i) {
	  exchange_values(i, k);
	  k = f(k);
	}
}

// Ex. 10.3

template<typename I, typename F>
	requires Mutable<I> && Transformation<F>
	  && std::is_same_v<I, domain_t<F>>
void cycle_from(I i, F f)
{
	// Precondition: The orbit of i under f is circular
	// Precondition: for_all n elem N deref(f^n(i)) is defined
	typename I::value_type tmp = source(i);
	I j = i;
	I k = f(i);
	while (k != i) {
	  sink(j) = source(k);
	  j = k;
	  k = f(k);
	}
	sink(j) = tmp;
}

// Ex. 10.4

template<typename I>
	requires Mutable<I> && IndexedIterator<I>
void reverse_n_indexed(I f, typename I::distance_type n)
{
	// Precondition: mutable_counted_range(f, n)
	typename I::distance_type i{0};
	n = predecessor(n);
	while (i < n) {
	  // n == (n_orig - 1) - i
	  exchange_values(f + i, f + n);
	  i = successor(i);
	  n = predecessor(n);
	}
}

template<typename I>
	requires Mutable<I> && BidirectionalIterator<I>
void reverse_bidirectional(I f, I l)
{
	// Precondition: mutable_bounded_range(f, l)
	while (true) {
	  if (f == l) return;
	  l = predecessor(l);
	  if (f == l) return;
	  exchange_values(f, l);
	  f = successor(f);
	}
}

template<typename I>
	requires Mutable<I> && BidirectionalIterator<I>
void reverse_n_bidirectional(I f, I l, typename I::distance_type n)
{
	// Precondition: mutable_bounded_range(f, l) && 0 <= n <= l - f
	reverse_swap_ranges(l, f, half_nonnegative(n));
}

template<typename I, typename B>
	requires Mutable<I> && ForwardIterator<I>
	  && Mutable<B> && BidirectionalIterator<B>
	  && std::is_same_v<typename I::value_type, typename B::value_type>
I reverse_n_with_buffer(I f_i, typename I::distance_type n, B f_b)
{
	// Precondition: mutable_counted_range(f_i, n)
	// Precondition: mutable_counted_range(f_b, n)
	return reverse_copy(f_b, copy_n(f_i, n, f_b).m1, f_i);
}

template<typename I>
	requires Mutable<I> && ForwardIterator<I>
I reverse_n_forward(I f, typename I::distance_type n)
{
	// Precondition: mutable_counted_range(f, n)
	typedef typename I::distance_type N;
	if (n < N{2}) return f + n;
	N h = half_nonnegative(n);
	N n_mod_2 = n - twice(n);
	I m = reverse_n_forward(f, h) + n_mod_2;
	I l = reverse_n_forward(m, h);
	swap_ranges_n(f, m, h);
	return l;
}

template<typename I, typename B>
	requires Mutable<I> && ForwardIterator<I>
	  && Mutable<B> && BidirectionalIterator<B>
	  && std::is_same_v<typename I::value_type, typename B::value_type>
I reverse_n_adaptive(I f_i, typename I::distance_type n_i,
  B f_b, typename B::distance_type n_b)
{
	// Precondition: mutable_counted_range(f_i, n_i)
	// Precondition: mutable_counted_range(f_b, n_b)
	typedef typename I::distance_type N;
	if (n_i < N{2}) return f_i + n_i;
	if (n_i <= n_b)
	  return reverse_n_with_buffer(f_i, n_i, f_b);
	N h_i = half_nonnegative(n_i);
	N n_mod_2 = n_i - twice(h_i);
	I m_i = reverse_n_adaptive(f_i, h_i, f_b, n_b) + n_mod_2;
	I l_i = reverse_n_adaptive(m_i, h_i, f_b, n_b);
	swap_ranges_n(f_i, m_i, h_i);
	return l_i;
}

// Ex. 10.6

template<typename I>
	requires RandomAccessIterator<I>
struct k_rotate_from_permutation_random_access
{
	typedef typename I::distance_type N;
	N k;
	N n_minus_k;
	I m_prime;
	k_rotate_from_permutation_random_access(I f, I m, I l)
	  : k(l - m), n_minus_k(m - f), m_prime(f + (l -m))
	{
	  // Precondition: bounded_range(f, l) && m elem [f, l)
	}
	I operator()(I x)
	{
	  // Precondition: x elem [f, l)
	  if (x < m_prime) return x + n_minus_k;
	  else return x - k;
	}
};

template<typename I>
	requires RandomAccessIterator<I>
struct k_rotate_from_permutation_indexed
{
	typedef typename I::distance_type N;
	N k;
	N n_minus_k;
	I f;
	k_rotate_from_permutation_indexed(I f, I m, I l)
	  : k(l - m), n_minus_k(m - f), f(f)
	{
	  // Precondition: bounded_range(f, l) && m elem [f, l)
	}
	I operator()(I x)
	{
	  // Precondition: x elem [f, l)
	  N i = x - f;
	  if (i < k) return x + n_minus_k;
	  else return f + (i - k);
	}
};

template<typename I, typename F>
	requires Mutable<I> && IndexedIterator<I>
	  && Transformation<F>
	  && std::is_same_v<I, domain_t<F>>
I rotate_cycles(I f, I m, I l, F from)
{
	// Precondition: mutable_bounded_range(f, l) && m elem [f, l)
	// Precondition: from is a from-permutation on [f, l)
	typedef typename I::distance_type N;
	N d = gcd<N, N>(m - f, l - m);
	while (count_down(d)) cycle_from(f + d, from);
	return f + (l - m);
}

template<typename I>
	requires Mutable<I> && IndexedIterator<I>
I rotate_indexed_nontrivial(I f, I m, I l)
{
	// Precondition: mutable_bounded_range(f, l) && f < m < l
	k_rotate_from_permutation_indexed<I> p(f, m, l);
	return rotate_cycles(f, m, l, p);
}

template<typename I>
	requires Mutable<I> && RandomAccessIterator<I>
I rotate_random_access_nontrivial(I f, I m, I l)
{
	// Precondition: mutable_bounded_range(f, l) && f < m < l
	k_rotate_from_permutation_random_access<I> p(f, m, l);
	return rotate_cycles(f, m, l, p);
}

template<typename I>
	requires Mutable<I> && BidirectionalIterator<I>
I rotate_bidirectional_nontrivial(I f, I m, I l)
{
	// Precondtion: mutable_bounded_range(f, l) && f < m < l
	reverse_bidirectional(f, m);
	reverse_bidirectional(m, l);
	pair<I, I> p = reverse_swap_ranges_bounded(m, l, f, m);
	reverse_bidirectional(p.m1, p.m2);
	if (m == p.m0) return p.m1;
	else return p.m0;
}

template<typename I>
	requires Mutable<I> && ForwardIterator<I>
void rotate_forward_annotated(I f, I m, I l)
{
	// Precondition: mutable_bounded_range(f, l) && f < m < l
	typedef typename I::distance_type N;
	N a = m - f;
	N b = l - m;
	while (true) {
	  pair<I, I> p = swap_ranges_bounded(f, m, m, l);
	  if (p.m0 == m && p.m1 == l) {
	    assert(a == b);
	    return;
	  }
	  f = p.m0;
	  if (f == m) {
	    assert(b > a);
	    m = p.m1;
	    b = b - a;
	  }
	  else {
	    assert(a > b);
	    a = a - b;
	  }
	}
}

template<typename I>
	requires Mutable<I> && ForwardIterator<I>
void rotate_forward_step(I& f, I& m, I l)
{
	// Precondition: mutable_bounded_range(f, l) && f < m < l
	I c = m;
	do {
	  swap_step(f, c);
	  if (f == m) m = c;
	} while (c != l);
}

template<typename I>
	requires Mutable<I> && ForwardIterator<I>
I rotate_forward_nontrivial(I f, I m, I l)
{
	// Precondition: mutable_bounded_range(f, l) && f < m < l
	rotate_forward_step(f, m, l);
	I m_prime = f;
	while (m != l) rotate_forward_step(f, m, l);
	return m_prime;
}

// Ex. 10.7

template<typename I>
	requires Mutable<I> && ForwardIterator<I>
I rotate_partial_nontrivial(I f, I m, I l)
{
	// Precondition: mutable_bounded_range(f, l) && f < m < l
	return swap_ranges(m, l, f);
}

template<typename I, typename B>
	requires Mutable<I> && ForwardIterator<I>
	  && Mutable<B> && BidirectionalIterator<B>
I rotate_with_buffer_nontrivial(I f, I m, I l, B f_b)
{
	// Precondition: mutable_bounded_range(f, l) && f < m < l
	// Precondition: mutable_counted_range(f_b, l - f)
	B l_b = copy(f, m, f_b);
	I m_prime = copy(m, l, f);
	copy(f_b, l_b, m_prime);
	return m_prime;
}

template<typename I, typename B>
	requires Mutable<I> && BidirectionalIterator<I>
	  && Mutable<B> && ForwardIterator<B>
I rotate_with_buffer_backward_nontrivial(I f, I m, I l, B f_b)
{
	// Precondition: mutable_bounded_range(f, l) && f < m < l
	// Precondition: mutable_counted_range(f_b, l - f)
	B l_b = copy(m, l, f_b);
	copy_backward(f, m, l);
	return copy(f_b, l_b, f);
}

template<typename I>
	requires Mutable<I> && IndexedIterator<I>
void reverse_indexed(I f, I l)
{
	// Precondition: mutable_bounded_range(f, l)
	reverse_n_indexed(f, l - f);
}

template<typename I>
	requires Mutable<I> && ForwardIterator<I>
void reverse_n_with_temporary_buffer(I f, typename I::distance_type n)
{
	// Precondition: mutable_counted_range(f, n)
	temporary_buffer<typename I::value_type> b(n);
	reverse_n_adaptive(f, n, begin(b), size(b));
}

template<typename I>
	requires Mutable<I> && ForwardIterator<I>
I rotate(I f, I m, I l)
{
	// Precondition: mutable_bounded_range(f, l) && m elem [f, l]
	if (m == f) return l;
	if (m == l) return f;
	return rotate_nontrivial(f, m, l,
	  typename I::iterator_category{});
}

template<typename I>
	requires Mutable<I> && ForwardIterator<I>
I rotate_nontrivial(I f, I m, I l, forward_iterator_tag)
{
	// Precondition: mutable_bounded_range(f, l) && f < m < l
	return rotate_forward_nontrivial(f, m, l);
}

template<typename I>
	requires Mutable<I> && BidirectionalIterator<I>
I rotate_nontrivial(I f, I m, I l, bidirectional_iterator_tag)
{
	// Precondition: mutable_bounded_range(f, l) && f < m < l
	return rotate_bidirectional_nontrivial(f, m, l);
}

template<typename I>
	requires Mutable<I> && IndexedIterator<I>
I rotate_nontrivial(I f, I m, I l, indexed_iterator_tag)
{
	// Precondition: mutable_bounded_range(f, l) && f < m < l
	return rotate_indexed_nontrivial(f, m, l);
}

template<typename I>
	requires Mutable<I> && RandomAccessIterator<I>
I rotate_nontrivial(I f, I m, I l, random_access_iterator_tag)
{
	// Precondition: mutable_bounded_range(f, l) && f < m < l
	return rotate_random_access_nontrivial(f, m, l);
}

// Proj. 10.1
// Proj. 10.2

