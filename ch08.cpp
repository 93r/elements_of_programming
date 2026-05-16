#include <concepts>

#include "ch01.hpp"
#include "ch02.hpp"
#include "ch03.hpp"
#include "ch04.hpp"
#include "ch06.hpp"
#include "ch07.hpp"
#include "ch08.hpp"

template<typename I>
	requires ForwardIterator<I>
I find_last(I f, I l)
{
	// Precondition: bounded_range(f, l) && f != l
	I t;
	do
	  advance_tail(t, f);
	while (f != l);
	return t;
}

template<typename I, typename S, typename Pred>
	requires ForwardLinker<S>
	  && std::is_same_v<I, typename S::iterator_type>
	  && UnaryPredicate<Pred> // should be UnaryPseudoPredicate<Pred>
	  && std::is_same_v<I, domain_t<Pred>>
pair< pair<I,I>, pair<I,I> >
split_linked(I f, I l, Pred p, S set_link)
{
	// Precondition: bounded_range(f, l)
	typedef pair<I,I> P;
	linker_to_tail<S> link_to_tail(set_link);
	I h0 = l; I t0 = l;
	I h1 = l; I t1 = l;
	if (f == l) goto s4;
	if (p(f)) { h1 = f; advance_tail(t1, f); goto s1; }
	else { h0 = f; adavance_tail(t0, f); goto s0; }
s0:	if (f == l) goto s4;
	if (p(f)) { h1 = f; advance_tail(t1, f); goto s3; }
	else { advance_tail(t0, f); goto s0; }
s1:	if (f == l) goto s4;
	if (p(f)) { advance_tail(t1, f); goto s1; }
	else { h0 = f; advance_tail(t0, f); goto s2; }
s2:	if (f == l) goto s4;
	if (p(f)) { link_to_tail(t1, f); goto s3; }
	else { advance_tail(t0, f); goto s2; }
s3:	if (f == l) goto s4;
	if (p(f)) { advance_tail(t1, f); goto s3; }
	else { linkt_to_tail(t0, f); goto s2; }
s4:	return pair<P,P>(P(h0, t0), P(h1, t1));
}

// Ex. 8.1

template<typename I, typename S, typename R>
	requires ForwardLinker<S>
	  && std::is_same_v<I, typename S::iterator_type>
	  && Relation<R> // should be PseudoRelation<R>
	  && std::is_same_v<I, domain_t<R>>
triple<I,I,I>
combine_linked_nonempty(I f0, I l0, I f1, I l1, R r)
{
	// Precondition: bounded_range(f0, l0) && bounded_range(f1, l1)
	// Precondition: f0 != l0 && f1 != l1 && disjoint(f0, l0, f1, l1)
	typedef triple<I,I,I> T;
	I h; I t;
	if (r(f1, f0)) { h = f1; advance_tail(t, f1); goto s1; }
	else { h = f0; advance_tail(t, f0); goto s0; }
s0:	if (f0 == l0) goto s2;
	if (r(f1, f0)) { link_to_tail(t, f1); goto s1; }
	else { advance_tail(t, f0); goto s0; }
s1:	if (f1 == l1) goto s3;
	if (r(f1, f0)) { advance_tail(t, f1); goto s1; }
	else { link_to_tail(t, f0); goto s0; }
s2:	set_link(t, f1); return T(h, t, l1);
s3:	set_link(t, f0); return T(h, t, l0);
}

// Ex. 8.2

template<typename I, typename S>
	requires ForwardLinker<S>
	  && std::is_same_v<I, typename S::iterator_type>
I reverse_append(I f, I l, I h, S set_link)
{
	// Precondition: bounded_range(f, l) && !elem(h, (inc f), (exc l))
	linker_to_head<I,S> link_to_head(set_link);
	while (f != l) link_to_head(h, f);
	return h;
}

template<typename I, typename S, typename P>
	requires ForwardLinker<S>
	  && std::is_same_v<I, typename S::iterator_type>
	  && UnaryPredicate<P>
	  && std::is_same_v<typename I::value_type, domain_t<P>>
pair< pair<I,I>, pair<I,I> >
partition_linked(I f, I l, P p, S set_link)
{
	//predicate_source<I, P> ps(p);
	auto ps = [p](I i) { return p(source(i)); };
	return split_linked(f, l, ps, set_link);
}

template<typename I, typename S, typename R>
	requires Readable<I>
	  && ForwardLinker<S>
	  && std::is_same_v<I, typename S::iterator_type>
	  && Relation<R>
	  && std::is_same_v<typename I::value_type, domain_t<R>>
pair<I, I>
merge_linked_nonempty(I f0, I l0, I f1, I l1, R r, S set_link)
{
	// Precondition: f0 != l0 && f1 != l1
	// Precondition: increasing_range(f0, l0, r)
	// Precondition: increasing_range(f1, l1, r)

	//relation_source<I, I, R> rs(r);
	auto rs = [r](I i0, I i1) { return r(source(i0), source(i1)); };
	triple<I, I, I> t = combine_linked_nonempty(f0, l0, f1, l1,
	  rs, set_link);
	set_link(find_last(t.m1, t.m2), l1);
	return pair<I, I>(t.m0, l1);
}

template<typename I, typename S, typename R>
	requires Readable<I>
	  && ForwardLinker<S>
	  && std::is_same_v<I, typename S::iterator_type>
	  && Relation<R>
	  && std::is_same_v<typename I::value_type, domain_t<R>>
pair<I, I>
sort_linked_nonempty_n(I f, typename I::distance_type n, R r, S set_link)
{
	// Precondition: counted_range(f, n) && n > 0 && weak_ordering(r)
	typedef typename I::distance_type N;
	typedef pair<I, I> P;
	if (n == N{1}) return P(f, successor(f));
	N h = half_nonnegative(n);
	P p0 = sort_linked_nonempty_n(f, h, r, set_link);
	P p1 = sort_linked_nonempty_n(p0.m1, n - h, r, set_link);
	return merge_linked_nonempty(p0.m0, p0.m1, p1.m0, p1.m1, r, set_link);
}

// Ex. 8.3
// Ex. 8.4

template<typename C>
	requires EmptyLinkedBifurcateCoordinate<C>
void tree_rotate(C& curr, C& prev)
{
	// Precondition: !empty(curr)
	C tmp = left_successor(curr);
	set_left_successor(curr, right_successor(curr));
	set_right_successor(curr, prev);
	if (empty(tmp)) { prev = tmp; return; }
	prev = curr;
	curr = tmp;
}

template<typename C, typename Proc>
	requires EmptyLinkedBifurcateCoordinate<C>
	  && Procedure<Proc>
	  && (arity_v<Proc> == 1)
	  && std::is_same_v<C, input_t<Proc, 0>>
Proc traverse_rotating(C c, Proc proc)
{
	// Precondition: tree(c)
	if (empty(c)) return proc;
	C curr = c;
	C prev;
	do {
	  proc(curr);
	  tree_rotate(curr, prev);
	} while (curr != c);
	do {
	  proc(curr);
	  tree_rotate(curr, prev);
	} while (curr != c);
	proc(curr);
	tree_rotate(curr, prev);
	return proc;
}

// Ex. 8.5

template<typename C>
	requires EmptyLinkedBifurcateCoordinate<C>
typename C::weight_type
weight_rotating(C c)
{
	// Precondition: tree(c)
	typedef typename C::weight_type N;
	return traverse_rotating(c, counter<C, N>{}).n / N{3};
}

template<typename C, typename Proc>
	requires EmptyLinkedBifurcateCoordinate<C>
	  && Procedure<Proc>
	  && (arity_v<Proc> == 1)
	  && std::is_same_v<C, input_t<Proc, 0>>
Proc traverse_phased_rotating(C c, int phase, Proc proc)
{
	// Precondition: tree(c) && 0 <= phase < 3
	phased_applicator<int, Proc> applicator {3, phase, 0, proc};
	return traverse_rotating(c, applicator).proc;
}

// Proj. 8.1

