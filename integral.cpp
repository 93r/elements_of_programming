#include <iostream>
#include <concepts>

template<typename T>
	requires std::integral<T>
T mul(T x, T y)
{
	return x * y;
}

int main()
{
	std::cout
	  << mul(2.0, 12.3)
	  << mul(2, 12)
	  << '\n'
	  ;
}

