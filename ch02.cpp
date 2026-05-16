#include <concepts>
#include <type_traits>

#include "ch01.hpp"
#include "ch02.hpp"

template<typename F>
	requires Transformation<F>
distance_t<F> distance(domain_t<F> x, domain_t<F> y, F f)
{
	// Precondition: y is reacheable from x under f
	//DistanceType<F> auto n(0);
	//DistanceType<F> auto one(1);
	typedef distance_t<F> N;
	N n{0};

	while (x != y) {
	  x = f(x);
	  n = n + N{1};
	}

	return n;
}

template<typename F, typename P>
	requires Transformation<F>
	  && UnaryPredicate<P>
	  && std::is_same_v<domain_t<F>, domain_t<P>>
domain_t<F> collision_point(const domain_t<F>& x, F f, P p)
{
	// Precondition: p(x) is defined
	if (!p(x)) return x;
	domain_t<F> slow = x; // slow = f^0(x)
	domain_t<F> fast = f(x); // fast = f^1(x)
		// n <- 0 (completed iterations)
	while (fast != slow) { // slow = f^n(x) && fast = f^2n+1(x)
	  slow = f(slow); // slow = f^n+1(x) && fast = f^2n+1(x)
	  if (!p(fast)) return fast;
	  fast = f(fast); // slow = f^n+1(x) && fast = f^2n+2(x)
	  if (!p(fast)) return fast;
	  fast = f(fast); // slow = f^n+1(x) && fast = f^2n+3(x)
		// n <- n + 1
	}
	return fast;
	// Postcondition: return value is terminal point or collision point
}

template<typename F, typename P>
	requires Transformation<F>
	  && UnaryPredicate<P>
	  && std::is_same_v<domain_t<F>, domain_t<P>>
bool terminating(const domain_t<F>& x, F f, P p)
{
	// Precondition: p(x) <=> f(x) is defined
	return !p(collision_point(x, f, p));
}

template<typename F>
	requires Transformation<F>
domain_t<F>
collision_point_nonterminating_orbit(const domain_t<F>& x, F f)
{
	domain_t<F> slow = x;		// slow = f^0(x)
	domain_t<F> fast = f(x);	// fast = f^1(x)
			// n <- 0 (completed iterations)
	while (fast != slow) {		// slow = f^n(x) && fast = f^2n+1(x)
	  slow = f(slow);		// slow = f^n+1(x) && fast = f^2n+1(x)
	  fast = f(fast);		// slow = f^n+1(x) && fast = f^2n+2(x)
	  fast = f(fast);		// slow = f^n+1(x) && fast = f^2n+3(x)
			// n <- n + 1
	}
	return fast;		// slow = f^n(x) && fast = f^2n+1(x)
	// Postcondtion: return value is collision point
}

template<typename F>
	requires Transformation<F>
bool circular_nonterminating_orbit(const domain_t<F>& x, F f)
{
	return x == f(collision_point_nonterminating_orbit(x, f));
}

template<typename F, typename P>
	requires Transformation<F> && UnaryPredicate<P>
	  && std::is_same_v<domain_t<F>, domain_t<P>>
bool circular(const domain_t<F>& x, F f, P p)
{
	// Preconditon: p(x) <=> f(x) is defined
	domain_t<F> y = collision_point(x, f, p);
	return p(y) && x == f(y);
}

template<typename F>
	requires Transformation<F>
domain_t<F> convergent_point(domain_t<F> x0, domain_t<F> x1, F f)
{
	// Precondition: (exists n elem(distance_t<F>)) n >= 0
	//   && f^n(x0) == f^n(x1)
	while (x0 != x1) {
	  x0 = f(x0);
	  x1 = f(x1);
	}
	return x0;
}

template<typename F>
	requires Transformation<F>
domain_t<F>
connection_point_nonterminating_orbit(const domain_t<F>& x, F f)
{
	return convergent_point(
	  x,
	  f(collision_point_nonterminating_orbit(x, f)),
	  f);
}

template<typename F, typename P>
	requires Transformation<F> && UnaryPredicate<P>
	  && std::is_same_v<domain_t<F>, domain_t<P>>
domain_t<F> connection_point(const domain_t<F>& x, F f, P p)
{
	// Precondition: p(x) <=> f(x) is defined
	domain_t<F> y = collision_point(x, f, p);
	if (!p(y)) return y;
	return convergent_point(x, f(y), f);
}

// Ex. 2.2
// Ex. 2.3

template<typename F>
	requires Transformation<F>
triple<distance_t<F>, distance_t<F>, domain_t<F>>
orbit_structure_nonterminating_orbit(const domain_t<F>& x, F f)
{
	typedef distance_t<F> N;
	domain_t<F> y = collision_point_nonterminating_orbit(x, f);
	return triple<N, N, domain_t<F>>{
	  distance(x, y, f),
	  distance(f(y), y, f),
	  y};
}

template<typename F, typename P>
	requires Transformation<F> && UnaryPredicate<P>
	  && std::is_same_v<domain_t<F>, domain_t<P>>
triple<distance_t<F>, distance_t<F>, domain_t<F>>
orbit_structure(const domain_t<F>& x, F f, P p)
{
	// Precondition: p(x) <=> f(x) is defined
	typedef distance_t<F> N;
	domain_t<F> y = connection_point(x, f, p);
	N m = distance(x, y, f);
	N n{0};
	if (p(y)) n = distance(f(y), y, f);
	// Terminating: m == h - 1 && n == 0
	// Otherwise: m == h && n == c - 1
	return triple<N, N, domain_t<F>>{m, n, y};
}

// Ex. 2.6
// Proj. 2.1

