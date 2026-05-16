#include <concepts>
#include <type_traits>

#include "ch01.hpp"
#include "ch02.hpp"
#include "ch03.hpp"

template<typename I, typename Op>
	requires std::integral<I> && BinaryOperation<Op>
domain_t<Op> power_left_associated(domain_t<Op> a, I n, Op op)
{
	// Precondition: n > 0
	if (n == I{1}) return a;
	return op(power_left_associated(a, n - I{1}, op), a);
}

template<typename I, typename Op>
	requires std::integral<I> && BinaryOperation<Op>
domain_t<Op> power_right_associated(domain_t<Op> a, I n, Op op)
{
	// Precondition: n > 0
	if (n == I{1}) return a;
	return op(a, power_right_associated(a, n - I{1}, op));
}

template<typename I, typename Op>
	requires std::integral<I> && BinaryOperation<Op>
domain_t<Op> power_0(domain_t<Op> a, I n, Op op)
{
	// Precondition: associative(op) && n > 0
	if (n == I{1}) return a;
	if (n % I{2} == I{0})
	  return power_0(op(a, a), n / I{2}, op);
	return op(power_0(op(a, a), n / I{2}, op), a);
}

template<typename I, typename Op>
	requires std::integral<I> && BinaryOperation<Op>
domain_t<Op> power_1(domain_t<Op> a, I n, Op op)
{
	// Precondition: associative(op) && n > 0
	if (n == I{1}) return a;
	domain_t<Op> r = power_1(op(a, a), n / I{2}, op);
	if (n % I{2} != I{0}) r = op(r, a);
	return r;
}

template<typename I, typename Op>
	requires std::integral<I> && BinaryOperation<Op>
domain_t<Op> power_accumulate_0(domain_t<Op> r, domain_t<Op> a, I n, Op op)
{
	// Precondition: associative(op) && n >= 0
	if (n == I{0}) return r;
	if (n % I{2} != I{0}) r = op(r, a);
	return power_accumulate_0(r, op(a, a), n / I{2}, op);
}

template<typename I, typename Op>
	requires std::integral<I> && BinaryOperation<Op>
domain_t<Op> power_accumulate_1(domain_t<Op> r, domain_t<Op> a, I n, Op op)
{
	// Precondition: associative(op) && n >= 0
	if (n == I{0}) return r;
	if (n == I{1}) return op(r, a);
	if (n % I{2} != I{0}) r = op(r, a);
	return power_accumulate_1(r, op(a, a), n / I{2}, op);
}

template<typename I, typename Op>
	requires std::integral<I> && BinaryOperation<Op>
domain_t<Op> power_accumulate_2(domain_t<Op> r, domain_t<Op> a, I n, Op op)
{
	// Precondition: associative(op) && n >= 0
	if (n % I{2} != I{0}) {
	  r = op(r, a);
	  if (n == I{1}) return r;
	} else if (n == I{0}) return r;
	return power_accumulate_2(r, op(a, a), n / I{2}, op);
}

template<typename I, typename Op>
	requires std::integral<I> && BinaryOperation<Op>
domain_t<Op> power_accumulate_3(domain_t<Op> r, domain_t<Op> a, I n, Op op)
{
	// Precondition: associative(op) && n >= 0
	if (n % I{2} != I{0}) {
	  r = op(r, a);
	  if (n == I{1}) return r;
	} else if (n == I{0}) return r;
	a = op(a, a);
	n = n / I{2};
	return power_accumulate_3(r, a, n, op);
}

template<typename I, typename Op>
	requires std::integral<I> && BinaryOperation<Op>
domain_t<Op> power_accumulate_4(domain_t<Op> r, domain_t<Op> a, I n, Op op)
{
	// Precondition: associative(op) && n >= 0
	while (true) {
	  if (n % I{2} != I{0}) {
	    r = op(r, a);
	    if (n == I{1}) return r;
	  } else if (n == I{0}) return r;
	  a = op(a, a);
	  n = n / I{2};
	}
}

template<typename I, typename Op>
	requires std::integral<I> && BinaryOperation<Op>
domain_t<Op> power_accumulate_positive_0(domain_t<Op> r, domain_t<Op> a, I n, Op op)
{
	// Precondition: associative(op) && n > 0
	while (true) {
	  if (n % I{2} != I{0}) {
	    r = op(r, a);
	    if (n == I{1}) return r;
	  }
	  a = op(a, a);
	  n = n / I{2};
	}
}

template<typename I, typename Op>
	requires std::integral<I> && BinaryOperation<Op>
domain_t<Op> power_accumulate_5(domain_t<Op> r, domain_t<Op> a, I n, Op op)
{
	// Precondition: associative(op) && n >= 0
	if (n == I{0}) return r;
	return power_accumulate_positive_0(r, a, n, op);
}

template<typename I, typename Op>
	requires std::integral<I> && BinaryOperation<Op>
domain_t<Op> power_2(domain_t<Op> a, I n, Op op)
{
	// Precondition: associative(op) && n > 0
	return power_accumulate_5(a, a, n - I{1}, op);
}

template<typename I, typename Op>
	requires std::integral<I> && BinaryOperation<Op>
domain_t<Op> power_3(domain_t<Op> a, I n, Op op)
{
	// Precondition: associative(op) && n > 0
	while (n % I{2} == I{0}) {
	  a = op(a, a);
	  n = n / I{2};
	}
	n = n / I{2};
	if (n == I{0}) return a;
	return power_accumulate_positive_0(a, op(a, a), n, op);
}

template<typename I, typename Op>
	requires std::integral<I> && BinaryOperation<Op>
domain_t<Op> power_accumulate_positive(domain_t<Op> r, domain_t<Op> a, I n, Op op)
{
	// Precondition: associative(op) && positive(n)
	while (true) {
	  if (odd(n)) {
	    r = op(r, a);
	    if (one(n)) return r;
	  }
	  a = op(a, a);
	  n = half_nonnegative(n);
	}
}

template<typename I, typename Op>
	requires std::integral<I> && BinaryOperation<Op>
domain_t<Op> power_accumulate(domain_t<Op> r, domain_t<Op> a, I n, Op op)
{
	// Precondition: associative(op) && !negative(n)
	if (zero(n)) return r;
	return power_accumulate_positive(r, a, n, op);
}

template<typename I, typename Op>
	requires std::integral<I> && BinaryOperation<Op>
domain_t<Op> power(domain_t<Op> a, I n, Op op)
{
	// Precondition: associative(op) && positive(n)
	while (even(n)) {
	  a = op(a, a);
	  n = half_nonnegative(n);
	}
	n = half_nonnegative(n);
	if (zero(n)) return a;
	return power_accumulate_positive(a, op(a, a), n, op);
}

template<typename I, typename Op>
	requires std::integral<I> && BinaryOperation<Op>
domain_t<Op> power(domain_t<Op> a, I n, Op op, domain_t<Op> id)
{
	// Precondition: associative(op) && !negative(n)
	if (zero(n)) return id;
	return power(a, n, op);
}

template<std::integral I>
pair<I, I> fibonacci_matrix_multiply(const pair<I, I> x, const pair<I, I> y)
{
	return pair<I, I> {
	  x.m0 * (y.m1 + y.m0) + x.m1 + y.m0,
	  x.m0 * y.m0 + x.m1 * y.m1};
}

template<std::integral I>
I fibonacci(I n)
{
	// Precondition: n >= 0
	if (n == I{0}) return I{0};
	return power(pair<I, I>(I{1}, I{0}),
	  n,
	  fibonacci_matrix_multiply<I>).m0;
}

// Ex. 3.3

