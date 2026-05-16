#include <iostream>
#include <concepts>
#include <type_traits>

#include "ch01.hpp"

template<typename F, typename N>
	requires std::integral<N> && UnaryTransform<F>
domain_t<F> power_unary(domain_t<F> x, N n, F f)
{
	// Precondition: n >= 0 && forall i elem N 0 < i <= n => f^i(x) is defined
	while (n != N{0}) {
	  n = n - N{1};
	  x = f(x);
	}
	return x;
}

int id(int x) { return x; }
int incr(int x) { return x + 1; }
int square(int x) { return x * x; }

int main()
{
	std::size_t a = arity_v<decltype(id)>;
	int res0 = power_unary(2, 3, id);
	int res1 = power_unary(2, 3, incr);
	int res2 = power_unary(2, 3, square);

	std::cout
	  << a
	  << ' '
	  << res0
	  << ' '
	  << res1
	  << ' '
	  << res2
	  << '\n';
}

