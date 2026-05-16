//#include <iostream>

#include <concepts>
#include <type_traits>

#include "ch01.hpp"
#include "ch02.hpp"
#include "ch03.hpp"
#include "ch04.hpp"
#include "ch05.hpp"

template<typename T>
	requires OrderedAdditiveGroup<T>
T abs(const T& a)
{
	if (a < T{0}) return -a;
	else return a;
}

template<typename T>
	requires CancellableMonoid<T>
T slow_remainder(T a, T b)
{
	// Precondition: a >= 0 && b > 0
	while (b >= a) a = a - b;
	return a;
}

template<typename T>
	requires ArchimedeanMonoid<T>
typename T::quotient_type slow_quotient(T a, T b)
{
	// Precondition: a >= 0 && b > 0
	typename T::quotient_type n {0};

	while (b <= a) {
	  a = a - b;
	  n = successor(n);
	}

	return a;
}

template<typename T>
	requires ArchimedeanMonoid<T>
T remainder_recursive(T a, T b)
{
	// Precondition: a >= b && b > 0
	if (a - b >= b) {
	  a = remainder_recursive(a, b + b);
	  if (a < b) return a;
	}

	return a - b;
}

template<typename T>
	requires ArchimedeanMonoid<T>
T remainder_nonnegative(T a, T b)
{
	// Precondition: a >= 0 && b > 0
	if (a < b) return a;
	return remainder_recursive(a, b);
}

template<typename T>
	requires HalvableMonoid<T>
T remainder_nonnegative_iterative(T a, T b)
{
	// Precondition: a >= 0 && b > 0
	if (a < b) return a;

	T c = largest_doubling(a, b);
	a = a - c;

	while (c != b) {
	  c = half(c);
	  if (c <= a) a = a - c;
	}

	return a;
}

template<typename T>
	requires ArchimedeanMonoid<T>
T largest_doubling(T a, T b)
{
	// Precondition: a >= b && b > 0
	while (b <= a - b) b = b + b;
	return b;
}

template<typename T>
	requires ArchimedeanMonoid<T>
T subtractive_gcd_nonzero(T a, T b)
{
	// Precondition: a > 0 && b > 0
	while (true) {
	  if (b < a) a = a - b;
	  else if (a < b) b = b - a;
	  else return a;
	}
}

template<typename T>
	requires EuclideanMonoid<T>
T subtractive_gcd(T a, T b)
{
	// Precondition: a >= 0 && b >= 0 && !(a == 0 && b == 0)
	while (true) {
	  if (b == T{0}) return a;
	  while (b <= a) a = a - b;
	  if (a == T{0}) return b;
	  while (a <= b) b = b - a;
	}
}

template<typename T>
	requires EuclideanMonoid<T>
T fast_subtractive_gcd(T a, T b)
{
	// Precondition: a >= 0 && b >= 0 && !(a == 0 && b == 0)
	while (true) {
	  if (b == T{0}) return a;
	  a = remainder_nonnegative(a, b);
	  if (a == T{0}) return b;
	  b = remainder_nonnegative(b, a);
	}
}

template<typename T>
	requires EuclideanSemiring<T>
T gcd(T a, T b)
{
	// Precondition: !(a == 0 && b == 0)
	while (true) {
	  if (b == T{0}) return a;
	  a = remainder(a, b);
	  if (a == T{0}) return b;
	  b = remainder(b, a);
	}
}

template<typename T, typename S>
	requires EuclideanSemimodule<T, S>
T gcd(T a, T b)
{
	// Precondition: !(a == 0 && b == 0)
	while (true) {
	  if (b == T{0}) return a;
	  a = remainder(a, b);
	  if (a == T{0}) return b;
	  b = remainder(b, a);
	}
}

// Ex. 5.3
// Proj. 5.2
template<typename T>
	requires (!std::is_floating_point_v<T> && std::is_arithmetic_v<T>)
T stein_gcd(T a, T b)
{
	if (b == T{0}) return a;
	else if (a == T{0}) return b;

	T r {1};

	if (b > a) { // should be std::swap
	  T tmp = a;
	  a = b;
	  b = tmp;
	}

	while (a != b) {
	  bool a_even = a % T{2} == T{0};
	  bool b_even = b % T{2} == T{0};

	  if (a_even && b_even) {
	    a = a / T{2};
	    b = b / T{2};
	    r = r * T{2};
	  }
	  else if (!a_even && !b_even) {
	    T tmp = b;
	    b = a / T{2} - b / T{2};
	    a = tmp;
	  }
	  else if (a_even) a = a / T{2};
	  else /* b_even */ b = b / T{2};
	}

	return a * r;
}

template<typename T>
	requires ArchimedeanMonoid<T>
pair<typename T::quotient_type, T>
quotient_remainder_nonnegative(T a, T b)
{
	// Precondition: a >= 0 && b > 0
	typedef typename T::quotient_type N;
	if (a < b) return pair<N, T>(N{0}, a);
	if (a - b < b) return pair<N, T>(N{1}, a - b);
	pair<N, T> q = quotient_remainder_nonnegative(a, b + b);
	N m = twice(q.m0);
	a = q.m1;
	if (a < b) return pair<N, T>(m, a);
	else return pair<N, T>(successor(m), a - b);
}

template<typename T>
	requires HalvableMonoid<T>
pair<typename T::quotient_type, T>
quotient_remainder_nonnegative_iterative(T a, T b)
{
	// Precondition: a >= 0 && b > 0
	typedef typename T::quotient_type N;
	if (a < b) return pair<N, T>(N{0}, a);
	T c = largest_doubling(a, b);
	a = a - c;
	N n{1};
	while (c != b) {
	  n = twice(n);
	  c = half(c);
	  if (c <= a) {
	    a = a - c;
	    n = successor(n);
	  }
	}
	return pair<N, T>(n, a);
}

template<typename Op>
	requires BinaryOperation<Op>
	  && ArchimedeanGroup<domain_t<Op>>
domain_t<Op> remainder(domain_t<Op> a, domain_t<Op> b, Op op)
{
	// Precondition: b != 0
	typedef domain_t<Op> T;
	T r;
	if (a < T{0})
	  if (b < T{0}) {
	    r = -rem(-a, -b);
	  }
	  else {
	    r = rem(-a, b);
	    if (r != T{0}) r = b - r;
	  }
	else
	  if (b < T{0}) {
	    r = rem(a, -b);
	    if (r != T{0}) r = b + r;
	  }
	  else {
	    r = rem(a, b);
	  }
	return r;
}

template<typename F>
	requires
	  //HomogeneousFunction<F> &&
	  (arity_v<F> == 2)
	  && ArchimedeanGroup<domain_t<F>>
	  && std::is_same_v<codomain_t<F>, pair<typename domain_t<F>::quotient_type, domain_t<F>>>
pair<typename domain_t<F>::quotient_type, domain_t<F>>
quotient_remainder(domain_t<F> a, domain_t<F> b, F quo_rem)
{
	// Precondition: b != 0
	typedef domain_t<F> T;
	pair<typename T::quotient_type, T> q_r;
	if (a < T{0}) {
	  if (b < T{0}) {
	    q_r = quo_rem(-a, -b);
	    q_r.m1 = -q_r.m1;
	  }
	  else {
	    q_r = quo_rem(-a, b);
	    if (q_r.m1 != T{0}) {
	      q_r.m1 = b - q_r.m1;
	      q_r.m0 = successor(q_r.m0);
	    }
	    q_r.m0 = -q_r.m0;
	  }
	}
	else {
	  if (b < T{0}) {
	    q_r = quo_rem(a, -b);
	    if (q_r.m1 != T{0}) {
	      q_r.m1 = b + q_r.m1;
	      q_r.m0 = successor(q_r.m0);
	    }
	    q_r.m0 = -q_r.m0;
	  }
	  else
	    q_r = quo_rem(a, b);
	}
	return q_r;
}

// Proj. 5.3

int main()
{
	/*
	std::cout
	  << stein_gcd(80, 40)
	  << '\n';
	  */
}

