#ifndef CH07_HPP
#define CH07_HPP

template<typename T>
	requires TotallyOrdered<T>
struct less
{
	bool operator()(const T& x, const T& y)
	{
	  return x < y;
	}
};

template<typename T>
concept BifurcateCoordinate =
	std::regular<T>
	&& std::integral<typename T::weight_type>
	&& requires(T x, T y) {
	  { empty(x) } -> std::same_as<bool>;
	  { has_left_successor(x) } -> std::same_as<bool>;
	  { has_right_successor(x) } -> std::same_as<bool>;
	  { left_successor(x) } -> std::same_as<T>;
	  { right_successor(x) } -> std::same_as<T>;
	  { !(left_successor(x) == y || right_successor(x) == y) || !empty(y) };
	};

enum class visit { pre, in, post };

template<typename T>
concept BidirectionalBifurcateCoordinate =
	BifurcateCoordinate<T>
	&& requires(T x) {
	  { has_predecessor(x) } -> std::same_as<bool>;
	  { empty(x) || has_predecessor(x) };
	  { predecessor(x) } -> std::same_as<T>;
	  { !has_left_successor(x) || predecessor(left_successor(x)) == x };
	  { !has_right_successor(x) || predecessor(right_successor(x)) == x };
	  { !has_predecessor(x) || (is_left_successor(x) || is_right_successor(x)) };
	};

template<typename T>
	requires BidirectionalBifurcateCoordinate<T>
bool is_left_successor(T j)
{
	// Precondition: has_predecessor(j)
	T i = predecessor(j);
	return has_left_successor(i) && left_successor(i) == j;
}

template<typename T>
	requires BidirectionalBifurcateCoordinate<T>
bool is_right_successor(T j)
{
	// Precondition: has_predecessor(j)
	T i = predecessor(j);
	return has_right_successor(i) && right_successor(i) == j;
}

#endif

