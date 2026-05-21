#ifndef CH04_HPP
#define CH04_HPP

template<typename R>
concept Relation =
	std::relation<codomain_t<R>, domain_t<R>, domain_t<R>>;

template<typename T>
concept TotallyOrdered =
	std::regular<T>
	&& requires(T p, T q) {
	  { p < q } -> std::same_as<bool>;
	  // total_ordering(<)
	};

#endif

