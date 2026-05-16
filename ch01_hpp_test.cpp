#include <iostream>
#include <concepts>
#include <type_traits>

#include "ch01.hpp"

int main()
{
	if constexpr (std::is_same_v<int,
	  input_type_helper<1, char, int, double>::type>)
	  std::cout << "types do match\n";
	else
	  std::cout << "NO match!!!\n";
}

