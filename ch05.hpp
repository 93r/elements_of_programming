#ifndef CH05_HPP
#define CH05_HPP

template<typename T>
concept AdditiveSemigroup =
	std::regular<T>
	&& requires(T x, T y) {
	  { x + y } -> std::same_as<T>;
	  // associative(+)
	  // commutative(+)
	};

template<typename T>
concept MultiplicativeSemigroup =
	std::regular<T>
	&& requires(T x, T y) {
	  { x * y } -> std::same_as<T>;
	  // associative(*)
	};

template<typename T>
concept AdditiveMonoid =
	AdditiveSemigroup<T>
	&& requires(T x) {
	  { T{0} } -> std::same_as<T>;
	  { x + T{0} == x };
	};

template<typename T>
concept MultiplicativeMonoid =
	MultiplicativeSemigroup<T>
	&& requires(T x) {
	  { T{1} } -> std::same_as<T>;
	  { x * T{1} == x };
	};

template<typename T>
concept AdditiveGroup =
	AdditiveMonoid<T>
	&& requires(T x, T y) {
	  { -x } -> std::same_as<T>;
	  { x - y } -> std::same_as<T>;
	  { x - y == x + -y };
	};

template<typename T>
concept MultiplicativeGroup =
	MultiplicativeMonoid<T>
	&& requires(T x, T y) {
	  { multiplicative_inverse(x) } -> std::same_as<T>;
	  // inverse_operation(multiplicative_inverse, 1, *);
	  { x / y } -> std::same_as<T>;
	};

template<typename T>
concept Semiring =
	AdditiveMonoid<T>
	&& MultiplicativeMonoid<T>
	&& requires(T a, T b, T c) {
	  { T{0} != T{1} };
	  { T{0} * a == a * T{0} && a * T{0} == T{0} };
	  { a * (b + c) == a * b + a * c
	    &&
	    (b + c) * a == b * a + c * a };
	};

template<typename T>
concept CommutativeSemiring =
	Semiring<T>; // && Commutative<T>

template<typename T>
concept Ring =
	AdditiveGroup<T>
	&& Semiring<T>;

template<typename T>
concept CommutativeRing =
	AdditiveGroup<T>
	&& CommutativeSemiring<T>;

template<typename T, typename S>
concept Semimodule =
	AdditiveMonoid<T>
	&& CommutativeSemiring<S>
	&& requires(S alpha, S beta, T a, T b) {
	  { alpha * (beta * a) == (alpha * beta) * a };
	  { (alpha + beta) * a == alpha * a + beta * a };
	  { alpha * (a + b) == alpha * a + alpha * b };
	  { T{1} * a == a };
	};

template<typename T, typename S>
concept Module =
	Semimodule<T, S>
	&& AdditiveGroup<T>
	&& Ring<S>;

template<typename T>
concept OrderedAdditiveSemigroup =
	AdditiveSemigroup<T>
	&& TotallyOrdered<T>
	&& requires(T a, T b, T c) {
	  { !(a < b) || a + c < b + c };
	};

template<typename T>
concept OrderedAdditiveMonoid =
	OrderedAdditiveSemigroup<T>
	&& AdditiveMonoid<T>;

template<typename T>
concept OrderedAdditiveGroup =
	OrderedAdditiveMonoid<T>
	&& AdditiveGroup<T>;

template<typename T>
concept CancellableMonoid =
	OrderedAdditiveMonoid<T>
	&& requires(T a, T b) {
	  { a - b } -> std::same_as<T>;
	  { !(b <= a) || a - b };
	  { (a - b) + b == a };
	};

template<typename T>
concept ArchimedeanMonoid =
	CancellableMonoid<T>
	&& requires(T a, T b) {
	  typename T::quotient_type;
	  std::integral<typename T::quotient_type>;
	  //{ !(a >= 0 && b > 0) || slow_remainder(a, b) terminates };
	};

template<typename T>
concept HalvableMonoid =
	ArchimedeanMonoid<T>
	&& requires(T a, T b) {
	  { half(a) } -> std::same_as<T>;
	  { !(b > 0 && a == b + b) || half(a) == b };
	};

template<typename T>
concept EuclideanMonoid =
	ArchimedeanMonoid<T>
	/*
	&& requires(T a, T b) {
	  { !(a > 0 && b > 0) || subtractive_gcd_nonzero(a, b) terminates };
	} */
	;

template<typename T>
concept EuclideanSemiring =
	CommutativeSemiring<T>
	&& requires(T a, T b) {
	  typename T::norm_type;
	  std::integral<typename T::norm_type>;
	  { w(a) } -> std::same_as<typename T::norm_type>;
	  { w(a) >= 0 };
	  { (!(w(a) == 0) || a == 0) && (!(a == 0) || w(a) == 0) };
	  { !(b != 0) || w(a*b) >= w(a) };
	  { remainder(a, b) } -> std::same_as<T>;
	  { quotient(a, b) } -> std::same_as<T>;
	  { !(b != 0) || a == quotient(a, b) * b + remainder(a, b) };
	  { !(b != 0) || w(remainder(a, b)) < w(b) };
	};

template<typename T, typename S>
concept EuclideanSemimodule =
	Semimodule<T, S>
	&& requires(T a, T b) {
	  { remainder(a, b) } -> std::same_as<T>;
	  { quotient(a, b) } -> std::same_as<S>;
	  { !(b != 0) || a == quotient(a, b) * b + remainder(a, b) };
	  //{ !(a != 0 || b != 0) || gcd(a, b) terminates };
	};

template<typename T>
concept ArchimedeanGroup =
	ArchimedeanMonoid<T>
	&& AdditiveGroup<T>;

template<typename T>
concept DiscreteArchimedeanSemiring =
	CommutativeSemiring<T>
	&& ArchimedeanMonoid<T>
	&& requires(T a, T b, T c) {
	  { !(a < b && 0 < c) || a * c < b * c };
	  { !(0 < a && a < 1) };
	};

template<typename T>
concept NonnegativeDiscreteArchimedeanSemiring =
	DiscreteArchimedeanSemiring<T>
	&& requires(T a) {
	  { 0 <= a };
	};

template<typename T>
concept DiscreteArchimedeanRing =
	DiscreteArchimedeanSemiring<T>
	&& AdditiveGroup<T>;

#endif

