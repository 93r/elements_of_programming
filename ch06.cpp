#include <concepts>
#include <type_traits>

#include "ch01.hpp"
#include "ch02.hpp"
#include "ch03.hpp"
#include "ch04.hpp"
#include "ch06.hpp"

template<typename I, typename Proc>
	requires Readable<I>
	  && Iterator<I>
	  && UnaryProcedure<Proc>
	  && std::is_same_v<typename I::value_type, domain_t<Proc>>
Proc for_each(I f, I l, Proc proc)
{
	// Precondition: readable_bounded_range(f, l)
	while (f != l) {
	  proc(source(f));
	  f = successor(f);
	}
	return proc;
}

template<typename I>
	requires Readable<I> && Iterator<I>
I find(I f, I l, const typename I::value_type& x)
{
	// Precondition: readable_bounded_range(f, l)
	while (f != l && source(f) != x)
	  f = successor(f);
	return f;
}

template<typename I, typename P>
	requires Readable<I> && Iterator<I>
	  && UnaryPredicate<P>
	  && std::is_same_v<typename I::value_type, domain_t<P>>
I find_if(I f, I l, P p)
{
	// Precondition: readable_bounded_range(f, l)
	while (f != l && !p(source(f)))
	  f = successor(f);
	return f;
}

// Ex. 6.1

template<typename I, typename P, typename J>
	requires Readable<I> && Iterator<I>
	  && UnaryPredicate<P>
	  && Iterator<J>
	  && std::is_same_v<typename I::value_type, domain_t<P>>
J count_if(I f, I l, P p, J j)
{
	// Precondition: readable_bounded_range(f, l)
	while (f != l) {
	  if (p(source(f))) j = successor(j);
	  f = successor(f);
	}
	return j;
}

// Ex. 6.2 --> done
template<typename I, typename P>
	requires Readable<I> && Iterator<I>
	  && CountingUnaryPredicate<P>
	  && std::is_same_v<typename I::value_type, domain_t<P>>
typename P::distance_type
count_if_for_each(I f, I l, P p)
{
	// Precondition: readable_bounded_range(f, l)
	P p_counted = for_each(f, l, p);
	return p_counted.n;
}

// Ex. 6.2 --> done

template<typename I, typename P>
	requires Readable<I> && Iterator<I>
	  && UnaryPredicate<P>
	  && std::is_same_v<typename I::value_type, domain_t<P>>
typename I::distance_type
count_if(I f, I l, P p)
{
	// Precondition: readable_bounded_range(f, l)
	return count_if(f, l, p, typename I::distance_type{0});
}

template<typename I, typename Op, typename F>
	requires Iterator<I>
	  && BinaryOperation<Op>
	  && UnaryFunction<F>
	  && std::is_same_v<I, domain_t<F>>
	  && std::is_same_v<codomain_t<F>, domain_t<Op>>
domain_t<Op> reduce_nonempty(I f, I l, Op op, F fun)
{
	// Precondition: bounded_range(f, l) && f != l
	// Precondition: partially_associative(op)
	// Precondition: forall x elem(f, l) fun(x) is defined
	domain_t<Op> r = fun(f);
	f = successor(f);
	while (f != l) {
	  r = op(r, fun(f));
	  f = successor(f);
	}
	return r;
}

template<typename I, typename Op, typename F>
	requires Iterator<I>
	  && BinaryOperation<Op>
	  && UnaryFunction<F>
	  && std::is_same_v<I, domain_t<F>>
	  && std::is_same_v<codomain_t<F>, domain_t<Op>>
domain_t<Op> reduce(I f, I l, Op op, F fun, const domain_t<Op>& z)
{
	// Precondition: bounded_range(f, l)
	// Precondition: partially_associative(op)
	// Precondition: forall x elem(f, l) fun(x) is defined
	if (f == l) return z;
	return reduce_nonempty(f, l, op, fun);
}

template<typename I, typename Op, typename F>
	requires Iterator<I>
	  && BinaryOperation<Op>
	  && UnaryFunction<F>
	  && std::is_same_v<I, domain_t<F>>
	  && std::is_same_v<codomain_t<F>, domain_t<Op>>
domain_t<Op> reduce_nonzeroes(I f, I l, Op op, F fun, const domain_t<Op>& z)
{
	// Precondition: bounded_range(f, l)
	// Precondition: partially_associative(op)
	// Precondition: forall x elem(f, l) fun(x) is defined
	domain_t<Op> x;
	do {
	  if (f == l) return z;
	  x = fun(f);
	  f = successor(f);
	} while (x == z);
	while (f != l) {
	  domain_t<Op> y = fun(f);
	  if (y != z) x = op(x, y);
	  f = successor(f);
	}
	return x;
}

template<typename I, typename Proc>
	requires Readable<I> && Iterator<I>
	  && Procedure<Proc>
	  && (arity_v<Proc> == 1)
	  && std::is_same_v<typename I::value_type, domain_t<Proc>>
pair<Proc, I> for_each_n(I f, typename I::distance_type n, Proc proc)
{
	// Precondition: readable_weak_range(f, n)
	while (!zero(n)) {
	  n = predecessor(n);
	  proc(source(f));
	  f = successor(f);
	}
	return pair<Proc, I>(proc, f);
}

template<typename I>
	requires Readable<I> && Iterator<I>
pair<I, typename I::distance_type>
find_n(I f, typename I::distance_type n, const typename I::value_type& x)
{
	// Preconditon: readable_weak_range(f, n)
	while (!zero(n) && source(f) != x) {
	  n = predecessor(n);
	  f = successor(f);
	}
	return pair<I, typename I::distance_type>(f, n);
}

// Ex. 6.3

template<typename I, typename P>
	requires Readable<I> && Iterator<I>
	  && UnaryPredicate<P>
	  && std::is_same_v<typename I::value_type, domain_t<P>>
I find_if_unguarded(I f, P p)
{
	// Precondition: exists l in readable_bounded_range(f, l) && some(f, l, p)
	while (!p(source(f))) f = successor(f);
	return f;
	// Postcondition: p(source(f))
}

template<typename I0, typename I1, typename R>
	requires Readable<I0> && Iterator<I0>
	  && Readable<I1> && Iterator<I1>
	  && std::relation<R, typename I0::value_type, typename I1::value_type>
	  && std::is_same_v<typename I0::value_type, typename I1::value_type> 
	  && std::is_same_v<typename I0::value_type, domain_t<R>>
pair<I0, I1> find_mismatch(I0 f0, I0 l0, I1 f1, I1 l1, R r)
{
	// Precondition: readable_bounded_range(f0, l0)
	// Precondition: readable_bounded_range(f1, l1)
	while (f0 != l0 && f1 != l1 && r(source(f0), source(f1))) {
	  f0 = successor(f0);
	  f1 = successor(f1);
	}
	return pair<I0, I1>(f0, f1);
}

// Ex. 6.4
// Ex. 6.5

template<typename I, typename R>
	requires Readable<I> && Iterator<I>
	  && std::relation<R, typename I::value_type, typename I::value_type>
	  && std::is_same_v<typename I::value_type, domain_t<R>>
I find_adjacent_mismatch(I f, I l, R r)
{
	// Precondition: readable_bounded_range(f, l)
	if (f == l) return l;
	typename I::value_type x = source(f);
	f = successor(f);
	while (f != l && r(x, source(f))) {
	  x = source(f);
	  f = successor(f);
	}
	return f;
}

template<typename I, typename R>
	requires Readable<I> && Iterator<I>
	  && std::relation<R, typename I::value_type, typename I::value_type>
	  && std::is_same_v<typename I::value_type, domain_t<R>>
bool relation_preserving(I f, I l, R r)
{
	// Precondition: readable_bounded_range(f, l)
	return l == find_adjacent_mismatch(f, l, r);
}

template<typename I, typename R>
	requires Readable<I> && Iterator<I>
	  && std::relation<R, typename I::value_type, typename I::value_type>
	  && std::is_same_v<typename I::value_type, domain_t<R>>
bool strictly_increasing_range(I f, I l, R r)
{
	// Precondition: readable_bounded_range(f, l) && weak_ordering(r)
	return relation_preserving(f, l, r);
}

template<typename R>
struct complement_of_converse {
	typedef domain_t<R> T;
	R r;
	complement_of_converse(const R& r) : r(r) { }
	bool operator()(const T& a, const T& b)
	{ return !r(b, a); }
};

template<typename I, typename R>
	requires Readable<I> && Iterator<I>
	  && std::relation<R, typename I::value_type, typename I::value_type>
	  && std::is_same_v<typename I::value_type, domain_t<R>>
bool increasing_range(I f, I l, R r)
{
	// Precondition: readable_bounded_range(f, l) && weak_ordering(r)
	return relation_preserving(f, l, complement_of_converse<R>{r});
}

template<typename I, typename P>
	requires Readable<I> && Iterator<I>
	  && UnaryPredicate<P>
	  && std::is_same_v<typename I::value_type, domain_t<P>>
bool partitioned(I f, I l, P p)
{
	// Precondition: readable_bounded_range(f, l)
	return l == find_if_not(find_if(f, l, p), l, p);
}

// Ex. 6.6

template<typename I, typename R>
	requires Readable<I> && ForwardIterator<I>
	  && std::relation<R, typename I::value_type, typename I::value_type>
	  && std::is_same_v<typename I::value_type, domain_t<R>>
I find_adjacent_mismatch_forward(I f, I l, R r)
{
	// Precondition: readable_bounded_range(f, l)
	if (f == l) return l;
	I t;
	do {
	  t = f;
	  f = successor(f);
	} while (f != l && r(source(t), source(f)));
	return f;
}

template<typename I, typename P>
	requires Readable<I> && ForwardIterator<I>
	  && UnaryPredicate<P>
	  && std::is_same_v<typename I::value_type, domain_t<P>>
I partition_point_n(I f, typename I::distance_type n, P p)
{
	// Precondition: readable_counted_range(f, n) && partitioned_n(f, n)
	while (!zero(n)) {
	  typename I::distance_type h = half_nonnegative(n);
	  I m = f + h;
	  if (p(source(m))) {
	    n = h;
	  }
	  else {
	    n = n - successor(h);
	    f = successor(f);
	  }
	}
	return f;
}

template<typename I, typename P>
	requires Readable<I> && ForwardIterator<I>
	  && UnaryPredicate<P>
	  && std::is_same_v<typename I::value_type, domain_t<P>>
I partition_point(I f, I l, P p)
{
	// Precondition: readable_bounded_range(f, l) && partitioned(f, l, p)
	return partition_point_n(f, l - f, p); // l - f cannot be right
}

template<typename R>
	requires std::relation<R, domain_t<R>, domain_t<R>>
struct lower_bound_predicate {
	typedef domain_t<R> T;
	const T& a;
	R r;
	lower_bound_predicate(const T& a, R r) : a(a), r(r) { }
	bool operator()(const T& x) { return !r(x, a); }
};

template<typename I, typename R>
	requires Readable<I> && ForwardIterator<I>
	  && std::relation<R, typename I::value_type, typename I::value_type>
	  && std::is_same_v<typename I::value_type, domain_t<R>>
I lower_bound_n(I f,
  typename I::distance_type n,
  const typename I::value_type& a,
  R r)
{
	// Precondition: weak_ordering(r) && increasing_counted_range(f, n, r)
	lower_bound_predicate<R> p(a, r);
	return partition_point_n(f, n, p);
}

template<typename R>
	requires std::relation<R, domain_t<R>, domain_t<R>>
struct upper_bound_predicate {
	typedef domain_t<R> T;
	const T& a;
	R r;
	upper_bound_predicate(const T& a, R r) : a(a), r(r) { }
	bool operator()(const T& x) { return r(a, x); }
};

template<typename I, typename R>
	requires Readable<I> && ForwardIterator<I>
	  && std::relation<R, typename I::value_type, typename I::value_type>
	  && std::is_same_v<typename I::value_type, domain_t<R>>
I upper_bound_n(I f,
  typename I::distance_type n,
  const typename I::value_type& a,
  R r)
{
	// Precondtion: weak_ordering(r) && increasing_counted_range(f, n, r)
	upper_bound_predicate<R> p(a, r);
	return partition_point_n(f, n, p);
}

// Ex. 6.7

template<typename I, typename P>
	requires Readable<I> && BidirectionalIterator<I>
	  && UnaryPredicate<P>
	  && std::is_same_v<typename I::value_type, domain_t<P>>
I find_backward_if(I f, I l, P p)
{
	// Precondition: (exc f) (inc l) is a readable bounded half-open on left range
	while (l != f && !p(souurce(predecessor(l))))
	  l = predecessor(l);
	return l;
}

// Ex. 6.8
// Ex. 6.9
// Proj. 6.1
// Proj. 6.2

// -------

struct irregular { using value_type = int ; }; 

template<typename T>
	requires Readable<T>
T id(T x) { return x; }

int main()
{
	/*
	int x = 0;
	int y = id(x);
	irregular ix;
	irregular iy = id(ix);
	*/
}

