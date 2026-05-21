#ifndef CH09_HPP
#define CH09_HPP

template<typename T>
concept Writable =
	requires(T x, typename T::value_type v) {
	  { sink(x) = v };
	};

template<typename T>
concept Mutable =
	Readable<T> && Writable<T>
	&& requires(T x, typename T::value_type v) {
	  { sink(x) } -> std::same_as<T&>;
	  { source(x) } -> std::same_as<T>;
	  { deref(x) } -> std::same_as<typename T::value_type&>;
	  { sink(x) = v, source(x) == v }; // aliased
	  { sink(x) == deref(x) };
	};

#endif

