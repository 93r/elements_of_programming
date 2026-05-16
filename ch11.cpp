#include <concepts>

#include "ch01.hpp"
#include "ch02.hpp"
#include "ch03.hpp"
#include "ch04.hpp"
#include "ch06.hpp"
#include "ch09.hpp"
#include "ch10.hpp"
#include "ch11.hpp"

// Ex. 11.1
// Ex. 11.2

template<typename I, typename P>
	requires Mutable<I> && ForwardIterator<I>
	  && UnaryPredicate<P>
	  && std::is_same_v<typename I::value_type, domain_t<P>>
I partition_semistable(I f, I l, P p)
{
	// Precondition: mutable_bounded_range(f, l)
	I i = find_if(f, l, p);
	if (i == l) return i;
	I j = successor(i);
	while (true) {
	  j = find_if_not(j, l, p);
	  if (j == l) return i;
	  swap_step(i, j);
	}
}

// Ex. 11.3
// Ex. 11.4
// Ex. 11.5

template<typename I, typename P>
	requires Mutable<I> && BidirectionalIterator<I>
	  && UnaryPredicate<P>
	  && std::is_same_v<typename I::value_type, domain_t<P>>
I partition_bidirectional(I f, I l, P p)
{
	// Precondition: mutable_bounded_range(f, l)
	while (true) {
	  f = find_if(f, l, p);
	  l = find_backward_if(f, l, p);
	  if (f == l) return f;
	  reverse_swap_step(l, f);
	}
}

// Ex. 11.6
// Ex. 11.7
// Ex. 11.8
// Ex. 11.9

template<typename I, typename B, typename P>
	requires Mutable<I> && ForwardIterator<I>
	  && Mutable<B> && ForwardIterator<B>
	  && std::is_same_v<typename I::value_type, typename B::value_type>
	  && UnaryPredicate<P>
	  && std::is_same_v<typename I::value_type, domain_t<P>>
I partition_stable_with_buffer(I f, I l, B f_b, P p)
{
	// Precondition: mutable_bounded_range(f, l)
	// Precondition: mutable_counted_range(f_b, l - f)
	pair<I, B> x = partition_copy(f, l, f, f_b, p);
	copy(f_b, x.m1, x.m0);
	return x.m0;
}

template<typename I, typename P>
	requires Mutable<I> && ForwardIterator<I>
	  && UnaryPredicate<P>
	  && std::is_same_v<typename I::value_type, domain_t<P>>
pair<I, I> partition_stable_singleton(I f, P p)
{
	// Precondition: readable_bounded_range(f, successor(f))
	I l = successor(f);
	if (!p(source(f))) f = l;
	return pair<I, I>(f, l);
}

template<typename I>
	requires Mutable<I> && ForwardIterator<I>
pair<I, I> combine_ranges(const pair<I, I>& x, const pair<I, I>& y)
{
	// Precondition: mutable_bounded_range(x.m0, y.m0)
	// Precondition: x.m1 elem [x.m0, y.m0]
	return pair<I, I>(rotate(x.m0, x.m1, y.m0), y.m1);
}

template<typename I, typename P>
	requires Mutable<I> && ForwardIterator<I>
	  && UnaryPredicate<P>
	  && std::is_same_v<typename I::value_type, domain_t<P>>
pair<I, I> partition_stable_n_nonempty(I f, typename I::distance_type n, P p)
{
	// Precondition: mutable_counted_range(f, n) && n > 0
	if (one(n)) return partition_stable_singleton(f, p);
	typename I::distance_type h = half_nonnegative(n);
	pair<I, I> x = partition_stable_n_nonempty(f, h, p);
	pair<I, I> y = partition_stable_n_nonempty(x.m1, n - h, p);
	return combine_ranges(x, y);
}

template<typename I, typename P>
	requires Mutable<I> && ForwardIterator<I>
	  && UnaryPredicate<P>
	  && std::is_same_v<typename I::value_type, domain_t<P>>
pair<I, I> partition_stable_n(I f, typename I::distance_type n, P p)
{
	// Precondition: mutable_counted_range(f, n)
	if (zero(n)) return pair<I, I>(f, f);
	return partition_stable_n_nonempty(f, n, p);
}

// Ex. 11.10

template<typename I, typename Op>
	requires Mutable<I> && ForwardIterator<I>
	  && BinaryOperation<Op>
	  && std::is_same_v<typename I::value_type, domain_t<Op>>
domain_t<Op> add_to_counter(I f, I l, Op op, domain_t<Op> x, const domain_t<Op>& z)
{
	if (x == z) return z;
	while (f != l) {
	  if (source(f) == z) {
	    sink(f) = x;
	    return z;
	  }
	  x = op(source(f), x);
	  sink(f) = z;
	  f = successor(f);
	}
	return x;
}

template<typename I, typename Op, typename F>
	requires Iterator<I> && BinaryOperation<Op>
	  && UnaryFunction<F>
	  && std::is_same_v<I, domain_t<F>>
	  && std::is_same_v<codomain_t<F>, domain_t<Op>>
domain_t<Op> reduce_balanced(I f, I l, Op op, F fun, const domain_t<Op>& z)
{
	// Precondition: bounded_range(f, l) && l - f < 2^64
	// Precondition: partially_associative(op)
	// Precondition: forall x elem [f, l) fun(x) is defined
	counter_machine<Op> c(op, z);
	while (f != l) {
	  c(fun(f));
	  f = successor(f);
	}
	transpose_operation<Op> t_op(op);
	return reduce_nonzeroes(c.f, c.l, t_op, z);
}

template<typename I, typename P>
	requires ForwardIterator<I>
	  && UnaryPredicate<P>
	  && std::is_same_v<typename I::value_type, domain_t<P>>
I partition_stable_iterative(I f, I l, P p)
{
	// Precondition: bounded_range(f, l) && l - f < 2^64
	return reduce_balanced(
	  f, l,
	  combine_ranges<I>,
	  partition_trivial<I, P>(p),
	  pair<I, I>(f, f)
	).m0;
}

// Ex. 11.11
// Ex. 11.12
// Ex. 11.13

template<typename I, typename B, typename R>
	requires Mutable<I> && ForwardIterator<I>
	  && Mutable<B> && ForwardIterator<B>
	  && std::is_same_v<typename I::value_type, typename B::value_type>
	  && Relation<R>
	  && std::is_same_v<typename I::value_type, domain_t<R>>
I merge_n_with_buffer(
  I f0, typename I::distance_type n0,
  I f1, typename I::distance_type n1,
  B f_b, R r)
{
	// Precondition: mergeable(f0, n0, f1, n1, r)
	// Precondition: mutable_counted_range(fb, n0)
	copy_n(f0, n0, f_b);
	return merge_copy_n(f_b, n0, f1, n1, f0, r).m2;
}

template<typename I, typename B, typename R>
	requires Mutable<I> && ForwardIterator<I>
	  && Mutable<B> && ForwardIterator<B>
	  && std::is_same_v<typename I::value_type, typename B::value_type>
	  && Relation<R>
	  && std::is_same_v<typename I::value_type, domain_t<R>>
I sort_n_with_buffer(I f, typename I::distance_type n, B f_b, R r)
{
	// Precondition: mutable_counted_range(f, n) && weak_ordering(r)
	// Precondition: mutable_counded_range(f_b, ceil(n/2))
	typename I::distance_type h = half_nonnegative(n);
	if (zero(h)) return f + n;
	I m = sort_n_with_buffer(f, h,     f_b, r);
	      sort_n_with_buffer(m, n - h, f_b, r);
	return merge_n_with_buffer(f, h, m, n - h, f_b, r);
}

template<typename I, typename R>
	requires Mutable<I> && ForwardIterator<I>
	  && Relation<R>
	  && std::is_same_v<typename I::value_type, domain_t<R>>
void merge_n_step_0(
  I f0, typename I::distance_type n0,
  I f1, typename I::distance_type n1,
  R r,
  I& f0_0, typename I::distance_type& n0_0,
  I& f0_1, typename I::distance_type& n0_1,
  I& f1_0, typename I::distance_type& n1_0,
  I& f1_1, typename I::distance_type& n1_1)
{
	// Precondition: mergeable(f0, n0, f1, n1, r)
	f0_0 = f0;
	n0_0 = half_nonnegative(n0);
	f0_1 = f0_0 + n0_0;
	f1_1 = lower_bound_n(f1, n1, source(f0_1), r);
	f1_0 = rotate(f0_1, f1, f1_1);
	n0_1 = f1_0 - f0_1;
	f1_0 = successor(f1_0);
	n1_0 = predecessor(n0 - n0_0);
	n1_1 = n1 - n0_1;
}

template<typename I, typename R>
	requires Mutable<I> && ForwardIterator<I>
	  && Relation<R>
	  && std::is_same_v<typename I::value_type, domain_t<R>>
void merge_n_step_1(
  I f0, typename I::distance_type n0,
  I f1, typename I::distance_type n1,
  R r,
  I& f0_0, typename I::distance_type& n0_0,
  I& f0_1, typename I::distance_type& n0_1,
  I& f1_0, typename I::distance_type& n1_0,
  I& f1_1, typename I::distance_type& n1_1)
{
	// Precondition: mergeable(f0, n0, f1, n1, r)
	f0_0 = f0;
	n0_1 = half_nonnegative(n1);
	f1_1 = f1 + n0_1;
	f0_1 = upper_bound_n(f0, n0, source(f1_1), r);
	f1_1 = successor(f1_1);
	f1_0 = rotate(f0_1, f1, f1_1);
	n0_0 = f0_1 - f0_0;
	n1_0 = n0 - n0_0;
	n1_1 = predecessor(n1 - n0_1);
}

template<typename I, typename B, typename R>
	requires Mutable<I> && ForwardIterator<I>
	  && Mutable<B> && ForwardIterator<B>
	  && std::is_same_v<typename I::value_type, typename B::value_type>
	  && Relation<R>
	  && std::is_same_v<typename I::value_type, domain_t<R>>
	  && std::convertible_to<typename B::distance_type, typename I::distance_type>
I merge_n_adaptive(
  I f0, typename I::distance_type n0,
  I f1, typename I::distance_type n1,
  B f_b, typename B::distance_type n_b,
  R r)
{
	// Precondition: mergeable(f0, n0, f1, n1, r)
	// Precondition: mutable_counted_range(f_b, n_b)
	typedef typename I::distance_type N;
	if (zero(n0) || zero(n1)) return f0 + n0 + n1;
	if (n0 <= N{n_b})
	  return merge_n_with_buffer(f0, n0, f1, n1, f_b, r);
	I f0_0; I f0_1; I f1_0; I f1_1;
	N n0_0; N n0_1; N n1_0; N n1_1;
	if (n0 < n1) merge_n_step_0(
	  f0, n0, f1, n1, r,
	  f0_0, n0_0, f0_1, n0_1,
	  f1_0, n1_0, f1_1, n1_1);
	else merge_n_step_1(
	  f0, n0, f1, n1, r,
	  f0_0, n0_0, f0_1, n0_1,
	  f1_0, n1_0, f1_1, n1_1);
	merge_n_adaptive(
	  f0_0, n0_0, f0_1, n0_1,
	  f_b, n_b, r);
	return merge_n_adaptive(
	  f1_0, n1_0, f1_1, n1_1,
	  f_b, n_b, r);
}

template<typename I, typename B, typename R>
	requires Mutable<I> && ForwardIterator<I>
	  && Mutable<B> && ForwardIterator<B>
	  && std::is_same_v<typename I::value_type, typename B::value_type>
	  && Relation<R>
	  && std::is_same_v<typename I::value_type, domain_t<R>>
I sort_n_adaptive(
  I f, typename I::distance_type n,
  B f_b, typename B::distance_type n_b,
  R r)
{
	// Precondition: mutable_counted_range(f, n) && weak_ordering(r)
	// Precondition: mutable_counted_range(f_b, n_b)
	typename I::distance_type h = half_nonnegative(n);
	if (zero(h)) return f + n;
	I m = sort_n_adaptive(f, h,     f_b, n_b, r);
	      sort_n_adaptive(m, n - h, f_b, n_b, r);
	return merge_n_adaptive(f, h, m, n - h, f_b, n_b, r);
}

// Ex. 11.14

template<typename I, typename R>
	requires Mutable<I> && ForwardIterator<I>
	  && Relation<R>
	  && std::is_same_v<typename I::value_type, domain_t<R>>
I sort_n(I f, typename I::distance_type n, R r)
{
	// Precondition: mutable_counted_range(f, n) && weak_ordering(r)
	temporary_buffer<typename I::value_type> b {half_nonnegative(n)};
	return sort_n_adaptive(f, n, begin(b), size(b), r);
}

// Proj. 11.1

