#ifndef CH01_HPP
#define CH01_HPP

template <typename> struct domain;
template <typename R, typename T> struct domain<R(T)> { typedef std::remove_cv_t<T> type; };
template <typename R, typename T> struct domain<R(T,T)> { typedef T type; };
template <typename R, typename T> struct domain<R(*)(T)> { typedef T type; };
template <typename R, typename T> struct domain<R(*)(T,T)> { typedef T type; };
template <typename F> using domain_t = typename domain<F>::type;

template <typename> struct codomain;
template <typename R, typename... Args> struct codomain<R(Args...)> { typedef R type; };
template <typename R, typename... Args> struct codomain<R(*)(Args...)> { typedef R type; };
template <typename F> using codomain_t = typename codomain<F>::type;

template <std::size_t, typename...> struct input_type_helper;
template <std::size_t N, typename Head, typename... Args>
struct input_type_helper<N, Head, Args...>
{ typedef input_type_helper<N-1, Args...>::type type; };
template <typename Head, typename... Args>
struct input_type_helper<0, Head, Args...>
{ typedef Head type; };

template <typename, std::size_t> struct input_type;
template <typename R, typename... Args, std::size_t N>
struct input_type<R(Args...), N>
{ typedef input_type_helper<N, Args...>::type type; };
template <typename R, typename... Args, std::size_t N>
struct input_type<R(*)(Args...), N>
{ typedef input_type_helper<N, Args...>::type type; };
template <typename F, std::size_t N> using input_t = typename input_type<F, N>::type;

template <typename> struct arity;
template <typename R, typename... Args>
struct arity<R(Args...)> { constexpr static std::size_t value = sizeof...(Args); };
template <typename R, typename... Args>
struct arity<R(*)(Args...)> { constexpr static std::size_t value = sizeof...(Args); };
template <typename F> inline constexpr std::size_t arity_v = arity<F>::value;

template<typename F>
concept UnaryFunction =
	(arity_v<F> == 1)
	&& std::regular<domain_t<F>>;

template<typename F>
concept HomogeneousFunction =
	(arity_v<F> > 0)
	&& std::regular<domain_t<F>>;

#endif

