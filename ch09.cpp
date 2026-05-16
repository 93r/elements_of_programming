#include <concepts>

#include "ch01.hpp"
#include "ch02.hpp"
#include "ch03.hpp"
#include "ch04.hpp"
#include "ch06.hpp"
#include "ch09.hpp"

template<typename I, typename O>
	requires Readable<I> && Iterator<I>
	  && Writable<O> && Iterator<I>
	  && std::is_same_v<typename I::value_type, typename O::value_type>
void copy_step(I& f_i, O& f_o)
{
	// Precondition: source(f_i) and sink(f_o) are defined
	sink(f_o) = source(f_i);
	f_i = successor(f_i);
	f_o = successor(f_o);
}

template<typename I, typename O>
	requires Readable<I> && Iterator<I>
	  && Writable<O> && Iterator<O>
	  && std::is_same_v<typename I::value_type, typename O::value_type>
O copy(I f_i, I l_i, O f_o)
{
	// Precondition: not_overlapped_forward(f_i, l_i, f_o, f_o + (l_i - f_i))
	while (f_i != l_i) copy_step(f_i, f_o);
	return f_o;
}

template<typename I, typename O>
	requires Readable<I> && Iterator<I>
	  && Writable<O> && Iterator<O>
	  && std::is_same_v<typename I::value_type, typename O::value_type>
pair<I, O> copy_bounded(I f_i, I l_i, O f_o, O l_o)
{
	// Precondition: not_overlapped_forward(f_i, l_i, f_o, l_o)
	while (f_i != l_i && f_o != l_o) copy_step(f_i, f_o);
	return pair<I, O>{f_i, f_o};
}

template<typename N>
	requires std::integral<N>
bool count_down(N& n)
{
	// Precondition: n >= 0
	if (zero(n)) return false;
	n = predecessor(n);
	return true;
}

template<typename I, typename O, typename N>
	requires Readable<I> && Iterator<I>
	  && Writable<O> && Iterator<O>
	  && std::is_same_v<typename I::value_type, typename O::value_type>
	  && std::integral<N>
pair<I, O> copy_n(I f_i, N n, O f_o)
{
	// Precondition: not_overlapped_forward(f_i, f_i_plus_n, f_o, f_o_plus_n)
	while (count_down(n)) copy_step(f_i, f_o);
	return pair<I, O>(f_i, f_o);
}

template<typename I, typename O>
	requires Readable<I> && BidirectionalIterator<I>
	  && Writable<O> && BidirectionalIterator<O>
	  && std::is_same_v<typename I::value_type, typename O::value_type>
void copy_backward_step(I& l_i, O& l_o)
{
	// Precondition: source(predecessor(l_i)) and sink(predecessor(l_o))
	// are defined
	l_i = predecessor(l_i);
	l_o = predecessor(l_o);
	sink(l_o) = source(l_i);
}

template<typename I, typename O>
	requires Readable<I> && BidirectionalIterator<I>
	  && Writable<O> && BidirectionalIterator<O>
	  && std::is_same_v<typename I::value_type, typename O::value_type>
O copy_backward(I f_i, I l_i, O l_o)
{
	// Precondition: not_overlapped_backward(f_i, l_i, l_o - (l_i - f_i), l_o)
	while (f_i != l_i) copy_backward_step(l_i, l_o);
	return l_o;
}

template<typename I, typename O>
	requires Readable<I> && BidirectionalIterator<I>
	  && Writable<O> && Iterator<O>
	  && std::is_same_v<typename I::value_type, typename O::value_type>
void reverse_copy_step(I& l_i, O& f_o)
{
	// Precondition: source(predecessor(l_i)) and sink(f_o) are defined
	l_i = predecessor(l_i);
	sink(f_o) = source(l_i);
	f_o = successor(f_o);
}

template<typename I, typename O>
	requires Readable<I> && Iterator<I>
	  && Writable<O> && BidirectionalIterator<O>
	  && std::is_same_v<typename I::value_type, typename O::value_type>
void reverse_copy_backward_step(I& f_i, O& l_o)
{
	// Precondition: source(f_i) and sink(predecessor(l_o)) are defined
	l_o = predecessor(l_o);
	sink(l_o) = source(f_i);
	f_i = successor(f_i);
}

template<typename I, typename O>
	requires Readable<I> && BidirectionalIterator<I>
	  && Writable<O> && Iterator<O>
	  && std::is_same_v<typename I::value_type, typename O::value_type>
O reverse_copy(I f_i, I l_i, O f_o)
{
	// Precondition: not_overlapped(f_i, l_i, f_o, f_o + (l_i - f_i))
	while (f_i != l_i) reverse_copy_step(l_i, f_o);
	return f_o;
}

template<typename I, typename O>
	requires Readable<I> && Iterator<I>
	  && Writable<O> && BidirectionalIterator<O>
	  && std::is_same_v<typename I::value_type, typename O::value_type>
O reverse_copy_backward(I f_i, I l_i, O l_o)
{
	// Precondition: not_overlapped(f_i, l_i, l_o - (l_i - f_i), l_o)
	while (f_i != l_i) reverse_copy_backward_step(f_i, l_o);
	return l_o;
}

// Ex. 9.1

template<typename I, typename O, typename P>
	requires Readable<I> && Iterator<I>
	  && Writable<O> && Iterator<O>
	  && std::is_same_v<typename I::value_type, typename O::value_type>
	  && UnaryPredicate<P>
	  && std::is_same_v<I, domain_t<P>>
O copy_select(I f_i, I l_i, O f_t, P p)
{
	// Precondition: not_overlapped_forward(f_i, l_i, f_t + n_t)
	// where n_t is an upper bound for the number of iterators satisfying p
	while (f_i != l_i)
	  if (p(f_i)) copy_step(f_i, f_t);
	  else f_i = successor(f_i);
	return f_t;
}

template<typename I, typename O, typename P>
	requires Readable<I> && Iterator<I>
	  && Writable<O> && Iterator<O>
	  && std::is_same_v<typename I::value_type, typename O::value_type>
	  && UnaryPredicate<P>
	  && std::is_same_v<I, domain_t<P>>
O copy_if(I f_i, I l_i, O f_t, P p)
{
	// Precondition: same as for copy_select
	//predicate_source<I, P> ps(p);
	auto ps = [p](I i) { return p(source(i)); };
	return copy_select(f_i, l_i, f_t, ps);
}

template<typename I, typename O_f, typename O_t, typename P>
	requires Readable<I> && Iterator<I>
	  && Writable<O_f> && Iterator<O_f>
	  && Writable<O_t> && Iterator<O_t>
	  && std::is_same_v<typename I::value_type, typename O_f::value_type>
	  && std::is_same_v<typename I::value_type, typename O_t::value_type>
	  && UnaryPredicate<P>
	  && std::is_same_v<I, domain_t<P>>
pair<O_f, O_t> split_copy(I f_i, I l_i, O_f f_f, O_t f_t, P p)
{
	// Precondition: see the book
	while (f_i != l_i)
	  if (p(f_i)) copy_step(f_i, f_t);
	  else copy_step(f_i, f_f);
	return pair<O_f, O_t>(f_f, f_t);
}

// Ex. 9.2

template<typename I, typename O_f, typename O_t, typename P>
	requires Readable<I> && Iterator<I>
	  && Writable<O_f> && Iterator<O_f>
	  && Writable<O_t> && Iterator<O_t>
	  && std::is_same_v<typename I::value_type, typename O_f::value_type>
	  && std::is_same_v<typename I::value_type, typename O_t::value_type>
	  && UnaryPredicate<P>
	  && std::is_same_v<I, domain_t<P>>
pair<O_f, O_t> partition_copy(I f_i, I l_i, O_f f_f, O_t f_t, P p)
{
	// Precondition: same as split_copy
	//predicate_source<I, P> ps(p);
	auto ps = [p](I i) { return p(source(i)); };
	return split_copy(f_i, l_i, f_f, f_t, ps);
}

template<typename I0, typename I1, typename O, typename R>
	requires Readable<I0> && Iterator<I0>
	  && Readable<I1> && Iterator<I1>
	  && Writable<O> && Iterator<O>
	  && BinaryPredicate<R>
	  && std::is_same_v<typename I0::value_type, typename O::value_type>
	  && std::is_same_v<typename I1::value_type, typename O::value_type>
	  && std::is_same_v<I0, input_t<R, 1>>
	  && std::is_same_v<I1, input_t<R, 0>>
O combine_copy(I0 f_i0, I0 l_i0, I1 f_i1, I1 l_i1, O f_o, R r)
{
	// Precondition: see the book
	while (f_i0 != l_i0 && f_i1 != l_i1)
	  if (r(f_i1, f_i0)) copy_step(f_i1, f_o);
	  else copy_step(f_i0, f_o);
	return copy(f_i1, l_i1, copy(f_i0, l_i0, f_o));
}

// Ex. 9.3

template<typename I0, typename I1, typename O, typename R>
	requires Readable<I0> && BidirectionalIterator<I0>
	  && Readable<I1> && BidirectionalIterator<I1>
	  && Writable<O> && BidirectionalIterator<O>
	  && BinaryPredicate<R>
	  && std::is_same_v<typename I0::value_type, typename O::value_type>
	  && std::is_same_v<typename I1::value_type, typename O::value_type>
	  && std::is_same_v<I0, input_t<R, 1>>
	  && std::is_same_v<I1, input_t<R, 0>>
O combine_copy_backward(I0 f_i0, I0 l_i0, I1 f_i1, I1 l_i1, O l_o, R r)
{
	// Precondition: see the book
	while (f_i0 != l_i0 && f_i1 != l_i1) {
	  if (r(predecessor(l_i1), predecessor(l_i0)))
	    copy_backward_step(l_i0, l_o);
	  else
	    copy_backward_step(l_i1, l_o);
	}
}

// Ex. 9.4

template<typename I0, typename I1, typename O, typename R>
	requires Readable<I0> && Iterator<I0>
	  && Readable<I1> && Iterator<I1>
	  && Writable<O> && Iterator<O>
	  && Relation<R>
	  && std::is_same_v<typename I0::value_type, typename O::value_type>
	  && std::is_same_v<typename I1::value_type, typename O::value_type>
	  && std::is_same_v<typename I0::value_type, domain_t<R>>
O merge_copy(I0 f_i0, I0 l_i0, I1 f_i1, I1 l_i1, O f_o, R r)
{
	// Precondition: in addition to that for combine_copy
	//   weak_ordering(r)
	//   && increasing_range(f_i0, l_i0, r)
	//   && increasing_range(f_i1, l_i1, r)
	auto rs = [r](I1 i1, I0 i0) { return r(source(i1), source(i0)); };
	return combine_copy(f_i0, l_i0, f_i1, l_i1, f_o, rs);
}

template<typename I0, typename I1, typename O, typename R>
	requires Readable<I0> && BidirectionalIterator<I0>
	  && Readable<I1> && BidirectionalIterator<I1>
	  && Writable<O> && BidirectionalIterator<O>
	  && Relation<R>
	  && std::is_same_v<typename I0::value_type, typename O::value_type>
	  && std::is_same_v<typename I1::value_type, typename O::value_type>
	  && std::is_same_v<typename I0::value_type, domain_t<R>>
O merge_copy_backward(I0 f_i0, I0 l_i0, I1 f_i1, I1 l_i1, O l_o, R r)
{
	// Precondition: in addition to that for combine_copy_backward
	//   weak_ordering(r)
	//   && increasing_range(f_i0, l_i0, r)
	//   && increasing_range(f_i1, l_i1, r)
	auto rs = [r](I1 i1, I0 i0) { return r(source(i1), source(i0)); };
	return combine_copy_backward(f_i0, l_i0, f_i1, l_i1, l_o, rs);
}

// Ex. 9.5
// Ex. 9.6
// Proj. 9.1

template<typename I0, typename I1>
	requires Mutable<I0> && Mutable<I1>
	  && std::is_same_v<typename I0::value_type, typename I1::value_type>
void exchange_values(I0 x, I1 y)
{
	// Precondition: deref(x) and deref(y) are defined
	auto t = source(x);
	sink(x) = source(y);
	sink(y) = t;
// Ex. 9.7
	// Postcondition: source(x) is in a valid state
	//   && source(y) is in a valid state
// Ex. 9.7 - end
}

template<typename I0, typename I1>
	requires Mutable<I0> && ForwardIterator<I0>
	  && Mutable<I1> && ForwardIterator<I1>
	  && std::is_same_v<typename I0::value_type, typename I1::value_type>
void swap_step(I0& f0, I1& f1)
{
	// Precondition: deref(f0) and deref(f1) are defined
	exchange_values(f0, f1);
	f0 = successor(f0);
	f1 = successor(f1);
}

template<typename I0, typename I1>
	requires Mutable<I0> && ForwardIterator<I0>
	  && Mutable<I1> && ForwardIterator<I1>
	  && std::is_same_v<typename I0::value_type, typename I1::value_type>
I1 swap_ranges(I0 f0, I0 l0, I1 f1)
{
	// Precondition: mutable_bounded_range(f0, l0)
	// Precondition: mutable_counted_range(f1, l0 - f0)
	while (f0 != l0) swap_step(f0, f1);
	return f1;
}

template<typename I0, typename I1>
	requires Mutable<I0> && ForwardIterator<I0>
	  && Mutable<I1> && ForwardIterator<I1>
	  && std::is_same_v<typename I0::value_type, typename I1::value_type>
pair<I0, I1> swap_ranges_bounded(I0 f0, I0 l0, I1 f1, I1 l1)
{
	// Precondition: mutable_bounded_range(f0, l0)
	// Precondition: mutable_bounded_range(f1, l1)
	while (f0 != l0 && f1 != l1) swap_step(f0, f1);
	return pair<I0, I1>(f0, f1);
}

template<typename I0, typename I1, typename N>
	requires Mutable<I0> && ForwardIterator<I0>
	  && Mutable<I1> && ForwardIterator<I1>
	  && std::is_same_v<typename I0::value_type, typename I1::value_type>
	  && std::integral<N>
pair<I0, I1> swap_ranges_n(I0 f0, I1 f1, N n)
{
	// Precondition: mutable_counted_range(f0, n)
	// Precondition: mutable_counted_range(f1, n)
	while (count_down(n)) swap_step(f0, f1);
	return pair<I0, I1>(f0, f1);
}

template<typename I0, typename I1>
	requires Mutable<I0> && BidirectionalIterator<I0>
	  && Mutable<I1> && ForwardIterator<I1>
	  && std::is_same_v<typename I0::value_type, typename I1::value_type>
void reverse_swap_step(I0& l0, I1& f1)
{
	// Precondition: deref(predecessor(l0)) and deref(f1) are defined
	l0 = predecessor(l0);
	exchange_values(l0, f1);
	f1 = successor(f1);
}

template<typename I0, typename I1>
	requires Mutable<I0> && BidirectionalIterator<I0>
	  && Mutable<I1> && ForwardIterator<I1>
	  && std::is_same_v<typename I0::value_type, typename I1::value_type>
I1 reverse_swap_ranges(I0 f0, I0 l0, I1 f1)
{
	// Precondition: mutable_bounded_range(f0, l0)
	// Precondition: mutable_counted_range(f1, l0 - f0)
	while (f0 != l0) reverse_swap_step(l0, f1);
	return f1;
}

template<typename I0, typename I1>
	requires Mutable<I0> && BidirectionalIterator<I0>
	  && Mutable<I1> && ForwardIterator<I1>
	  && std::is_same_v<typename I0::value_type, typename I1::value_type>
pair<I0, I1> reverse_swap_ranges_bounded(I0 f0, I0 l0, I1 f1, I1 l1)
{
	// Precondition: mutable_bounded_range(f0, l0)
	// Precondition: mutable_bounded_range(f1, l1)
	while (f0 != l0 && f1 != l1)
	  reverse_swap_step(l0, f1);
	return pair<I0, I1>(l0, f1);
}

template<typename I0, typename I1, typename N>
	requires Mutable<I0> && BidirectionalIterator<I0>
	  && Mutable<I1> && ForwardIterator<I1>
	  && std::is_same_v<typename I0::value_type, typename I1::value_type>
	  && std::integral<N>
pair<I0, I1> reverse_swap_ranges_n(I0 l0, I1 f1, N n)
{
	// Precondition: mutable_counted_range(l0 - n, n)
	// Precondition: mutable_counted_range(f1, n)
	while (count_down(n)) reverse_swap_step(l0, f1);
	return pair<I0, I1>(l0, f1);
}

