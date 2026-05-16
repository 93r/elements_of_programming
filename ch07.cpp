#include <concepts>

#include "ch01.hpp"
#include "ch02.hpp"
#include "ch03.hpp"
#include "ch04.hpp"
#include "ch06.hpp"
#include "ch07.hpp"

template<typename C>
	requires BifurcateCoordinate<C>
typename C::weight_type
weight_recursive(C c)
{
	// Precondition: tree(c)
	typedef typename C::weight_type N;
	if (empty(c)) return N{0};
	N l{0};
	N r{0};
	if (has_left_successor(c))
	  l = weight_recursive(left_successor(c));
	if (has_right_successor(c))
	  r = weight_recursive(right_successor(c));
	return successor(l + r);
}

template<typename C>
	requires BifurcateCoordinate<C>
typename C::weight_type
height_recursive(C c)
{
	// Precondition: tree(c)
	typedef typename C::weight_type N;
	if (empty(c)) return N{0};
	N l{0};
	N r{0};
	if (has_left_successor(c))
	  l = height_recursive(left_successor(c));
	if (has_right_successor(c))
	  r = height_recursive(right_successor(c));
	return successor(max(l, r));
}

template<typename C, typename Proc>
	requires BifurcateCoordinate<C>
	  && Procedure<Proc> && (arity_v<Proc> == 2)
	  && std::is_same_v<visit, input_t<Proc, 0>>
	  && std::is_same_v<C, input_t<Proc, 1>>
Proc traverse_nonempty(C c, Proc proc)
{
	// Precondition: tree(c) && !empty(c)
	proc(visit::pre, c);
	if (has_left_successor(c))
	  proc = traverse_nonempty(left_successor(c), proc);
	proc(visit::in, c);
	if (has_right_successor(c))
	  proc = traverse_nonempty(right_successor(c), proc);
	proc(visit::post, c);
	return proc;
}

// Ex. 7.1

template<typename C>
	requires BidirectionalBifurcateCoordinate<C>
int traverse_step(visit& v, C c)
{
	// Precondition: has_predecessor(c) || v != visit::post
	switch (v) {
	case visit::pre:
	  if (has_left_successor(c)) {
	    c = left_successor(c);
	    return 1;
	  }
	  v = visit::in;
	  return 0;

	case visit::in:
	  if (has_right_successor(c)) {
	    v = visit::pre;
	    c = right_successor(c);
	    return 1;
	  }
	  v = visit::post;
	  return 0;

	case visit::post:
	  if (is_left_successor(c))
	    v = visit::in;
	  c = predecessor(c);
	  return -1;
	}
}

template<typename C>
	requires BidirectionalBifurcateCoordinate<C>
bool reachable(C x, C y)
{
	// Precondition: tree(x)
	if (empty(x)) return false;
	C root = x;
	visit v = visit::pre;
	do {
	  if (x == y) return true;
	  traverse_step(v, x);
	} while (x != root || v != visit::post);
	return false;
}

template<typename C>
	requires BidirectionalBifurcateCoordinate<C>
typename C::weight_type
weight(C c)
{
	// Precondition: tree(c)
	typedef typename C::weight_type N;
	if (empty(c)) return N{0};
	C root = c;
	visit v = visit::pre;
	N n{1}; // Invariant: n is count of visit::pre visits so far
	do {
	  traverse_step(v, c);
	  if (v == visit::pre) n = successor(n);
	} while (c != root || v != visit::post);
	return n;
}

// Ex. 7.2

template<typename C>
	requires BidirectionalBifurcateCoordinate<C>
typename C::weight_type
height(C c)
{
	// Precondition: tree(c)
	typedef typename C::weight_type N;
	if (empty(c)) return N{0};
	C root = c;
	visit v = visit::pre;
	N n{1}; // Invariant: n is max of height of visit::pre visits so far
	N m{1}; // Invariant: m is height of current visit::pre visit
	do {
	  m = (m - N{1}) + N{traverse_step(v, c) + 1};
	  n = max(n, m);
	} while (c != root || v != visit::post);
	return n;
}

template<typename C, typename Proc>
	requires BidirectionalBifurcateCoordinate<C>
	  && Procedure<Proc> && (arity_v<Proc> == 2)
	  && std::is_same_v<visit, input_t<Proc, 0>>
	  && std::is_same_v<C, input_t<Proc, 1>>
Proc traverse(C c, Proc proc)
{
	// Precondition: tree(c)
	if (empty(c)) return proc;
	C root = c;
	visit v = visit::pre;
	proc(visit::pre, c);
	do {
	  traverse_step(v, c);
	  proc(v, c);
	} while (c != root || v != visit::post);
	return proc;
}

// Ex. 7.3
// Proj. 7.1
// Proj. 7.2

template<typename C0, typename C1>
	requires BifurcateCoordinate<C0>
	  && BifurcateCoordinate<C1>
bool bifurcate_isomorphic_nonempty(C0 c0, C1 c1)
{
	// Precondition: tree(c0) && tree(c1) && !empty(c0) && !empty(c1)
	if (has_left_successor(c0))
	  if (has_left_successor(c1)) {
	    if (!bifurcate_isomorphic_nonempty(left_successor(c0), left_successor(c1)))
	      return false;
	  } else return false;
	else if (has_left_successor(c1)) return false;
	if (has_right_successor(c0))
	  if (has_right_successor(c1)) {
	    if (!bifurcate_isomorphic_nonempty(right_successor(c0), right_successor(c1)))
	      return false;
	  } else return false;
	else if (has_right_successor(c1)) return false;
	return true;
}

template<typename C0, typename C1>
	requires BidirectionalBifurcateCoordinate<C0>
	  && BidirectionalBifurcateCoordinate<C1>
bool bifurcate_isomorphic(C0 c0, C1 c1)
{
	// Precondition: tree(c0) && tree(c1)
	if (empty(c0)) return empty(c1);
	if (empty(c1)) return false;
	C0 root0 = c0;
	visit v0 = visit::pre;
	visit v1 = visit::pre;
	while (true) {
	  traverse_step(v0, c0);
	  traverse_step(v1, c1);
	  if (v0 != v1) return false;
	  if (c0 == root0 && v0 == visit::post) return true;
	}
}

template<typename I0, typename I1, typename R>
	requires Readable<I0> && Iterator<I0>
	  && Readable<I1> && Iterator<I1>
	  && std::is_same_v<typename I0::value_type, typename I1::value_type>
	  && std::relation<R, typename I0::value_type, typename I1::value_type>
	  && std::is_same_v<typename I0::value_type, domain_t<R>>
bool lexicographical_equivalent(I0 f0, I0 l0, I1 f1, I1 l1, R r)
{
	// Precondition: readable_bounded_range(f0, l0)
	// Precondition: readable_bounded_range(f1, l1)
	// Precondition: equivalence(r)
	pair<I0, I1> p = find_mismatch(f0, l0, f1, l1, r);
	return p.m0 == l0 && p.m1 == l1;
}

template<typename T>
	requires std::regular<T>
struct equal
{
	bool operator()(const T& x, const T& y)
	{
	  return x == y;
	}
};

template<typename I0, typename I1>
	requires Readable<I0> && Iterator<I0>
	  && Readable<I1> && Iterator<I1>
	  && std::is_same_v<typename I0::value_type, typename I1::value_type>
bool lexicographical_equal(I0 f0, I0 l0, I1 f1, I1 l1)
{
	return lexicographical_equivalent(f0, l0, f1, l1,
	  equal<typename I0::value_type>());
}

template<typename C0, typename C1, typename R>
	requires Readable<C0> && BifurcateCoordinate<C0>
	  && Readable<C1> && BifurcateCoordinate<C1>
	  && std::is_same_v<typename C0::value_type, typename C1::value_type>
	  && std::relation<R, typename C0::value_type, typename C1::value_type>
	  && std::is_same_v<typename C0::value_type, domain_t<R>>
bool bifurcate_equivalent_nonempty(C0 c0, C1 c1, R r)
{
	// Precondition: readable_tree(c0) && readable_tree(c1)
	// Precondition: !empty(c0) && !empty(c1)
	// Precondition: equivalence(r)
	if (!r(source(c0), source(c1))) return false;
	if (has_left_successor(c0))
	  if (has_left_successor(c1)) {
	    if (!bifurcate_equivalent_nonempty(left_successor(c0), left_successor(c1)))
	      return false;
	  } else return false;
	else if (has_left_successor(c1)) return false;
	if (has_right_successor(c0))
	  if (has_right_successor(c1)) {
	    if (!bifurcate_equivalent_nonempty(right_successor(c0), right_successor(c1)))
	      return false;
	  } else return false;
	else if (has_right_successor(c1)) return false;
	return true;
}

template<typename C0, typename C1, typename R>
	requires Readable<C0>
	  && BidirectionalBifurcateCoordinate<C0>
	  && Readable<C1>
	  && BidirectionalBifurcateCoordinate<C1>
	  && std::is_same_v<typename C0::value_type, typename C1::value_type>
	  && std::relation<R, typename C0::value_type, typename C1::value_type>
	  && std::is_same_v<typename C0::value_type, domain_t<R>>
bool bifurcate_equivalent(C0 c0, C1 c1, R r)
{
	// Precondition: readable_tree(c0) && readable_tree(c1)
	// Precondition: equivalence(r)
	if (empty(c0)) return empty(c1);
	if (empty(c1)) return false;
	C0 root0 = c0;
	visit v0 = visit::pre;
	visit v1 = visit::pre;
	while (true) {
	  if (v0 == visit::pre && !r(source(c0), source(c1)))
	    return false;
	  traverse_step(v0, c0);
	  traverse_step(v1, c1);
	  if (v0 != v1) return false;
	  if (c0 == root0 && v0 == visit::post) return true;
	}
}

template<typename I0, typename I1, typename R>
	requires Readable<I0> && Iterator<I0>
	  && Readable<I1> && Iterator<I1>
	  && std::is_same_v<typename I0::value_type, typename I1::value_type>
	  && std::relation<R, typename I0::value_type, typename I1::value_type>
	  && std::is_same_v<typename I0::value_type, domain_t<R>>
bool lexicographical_compare(I0 f0, I0 l0, I1 f1, I1 l1, R r)
{
	// Precondition: readable_bounded_range(f0, l0)
	// Precondition: readable_bounded_range(f1, l1)
	// Precondition: weak_ordering(r)
	while (true) {
	  if (f1 == l1) return false;
	  if (f0 == l0) return true;
	  if (r(source(f0), source(f1))) return true;
	  if (r(source(f1), source(f0))) return false;
	  f0 = successor(f0);
	  f1 = successor(f1);
	}
}

template<typename I0, typename I1>
	requires Readable<I0> && Iterator<I0>
	  && Readable<I1> && Iterator<I1>
	  && std::is_same_v<typename I0::value_type, typename I1::value_type>
bool lexicographical_less(I0 f0, I0 l0, I1 f1, I1 l1)
{
	return lexicographical_compare(f0, l0, f1, l1,
	  less<typename I0::value_type>());
}

// Ex. 7.4
// Ex. 7.5
// Ex. 7.6

template<typename C0, typename C1, typename R>
	requires Readable<C0>
	  && BidirectionalBifurcateCoordinate<C0>
	  && Readable<C1>
	  && BidirectionalBifurcateCoordinate<C1>
	  && std::is_same_v<typename C0::value_type, typename C1::value_type>
	  && std::relation<R, typename C0::value_type, typename C1::value_type>
	  && std::is_same_v<typename C0::value_type, domain_t<R>>
bool bifurcate_compare(C0 c0, C1 c1, R r)
{
	// Precondition: readable_tree(c0) && readable_tree(c1)
	// Precondition: weak_ordering(r)
	if (empty(c1)) return false;
	if (empty(c0)) return true;
	C0 root0 = c0;
	visit v0 = visit::pre;
	visit v1 = visit::pre;
	while (true) {
	  if (v0 == visit::pre) {
	    if (r(source(c0), source(c1))) return true;
	    if (r(source(c1), source(c0))) return false;
	  }
	  traverse_step(v0, c0);
	  traverse_step(v1, c1);
	  if (v0 != v1) return v0 > v1;
	  if (c0 == root0 && v0 == visit::post) return false;
	}
}

// Proj. 7.3

int main()
{
}

