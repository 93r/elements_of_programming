#ifndef CH03_HPP
#define CH03_HPP

template<typename Op>
concept BinaryOperation =
	arity_v<Op> == 2
	&& std::is_same_v<codomain_t<Op>, domain_t<Op>>;

template<typename Proc>
concept UnaryProcedure =
	arity_v<Proc> == 1
	&& std::is_same_v<codomain_t<Proc>, void>;

template<typename Proc>
concept BinaryProcedure =
	arity_v<Proc> == 2
	&& std::is_same_v<codomain_t<Proc>, void>;

template<typename Proc>
concept Procedure = UnaryProcedure<Proc> || BinaryProcedure<Proc>;

template<typename I> requires std::integral<I>
I successor(I n) { return n + I{1}; }

template<typename I> requires std::integral<I>
I predecessor(I n) { return n - I{1}; }

template<typename I> requires std::integral<I>
I twice(I n) { return n + n; }

template<typename I> requires std::integral<I>
I half_nonnegative(I n) { return n / I{2}; }

template<typename I> requires std::integral<I>
I binary_scale_down_nonnegative(I n, I k)
{
	if (k == I{0}) return n;
	while (k > I{0}) {
	  n = n / (I{1} << k); // consider using twice()
	  k = predecessor(k);
	}
	return n;
}

template<std::integral I>
I binary_scale_up_nonnegative(I n, I k)
{
	if (k == I{0}) return n;
	while (k > I{0}) {
	  n = n * (I{1} << k);
	  k = predecessor(k);
	}
	return n;
}

template<std::integral I>
bool positive(I n) { return n > I{0}; }

template<std::integral I>
bool negative(I n) { return n < I{0}; }

template<std::integral I>
bool zero(I n) { return n == I{0}; }

template<std::integral I>
bool one(I n) { return n == I{1}; }

template<std::integral I>
bool even(I n) { return n % I{2} == I{0}; }

template<std::integral I>
bool odd(I n) { return n % I{2} == I{1}; }


#endif

