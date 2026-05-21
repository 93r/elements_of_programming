#ifndef CH02_HPP
#define CH02_HPP

/*
template<typename T>
concept DistanceType =
  std::is_integral_v<typename T::distance_t>
  || std::is_integral_v<T>;
  */

template<typename F>
concept UnaryTransform = arity_v<F> == 1 && std::is_same_v<domain_t<F>, codomain_t<F>>;

template<typename F>
concept BinaryTransform = arity_v<F> == 2 && std::is_same_v<domain_t<F>, codomain_t<F>>;

template<typename P>
concept UnaryPredicate = arity_v<P> == 1 && std::is_same_v<codomain_t<P>, bool>;

template<typename P>
concept BinaryPredicate = arity_v<P> == 2 && std::is_same_v<codomain_t<P>, bool>;

template<typename F>
concept Transformation = UnaryTransform<F> || BinaryTransform<F>;

template<typename T>
using distance_t = long long; // should be std::size_t

template<typename T0, typename T1>
struct pair { T0 m0; T1 m1; };

template<typename T0, typename T1, typename T2> 
struct triple { T0 m0; T1 m1; T2 m2; };

#endif

