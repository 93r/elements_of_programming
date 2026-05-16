#include <iostream>
#include <ranges>
#include <algorithm>
#include <vector>

int main()
{
	std::vector<int> xs {23, 5, 0, 99, 43, 7};
	std::ranges::sort(xs);
	for (auto i : xs) std::cout << i;
	std::cout << '\n';
}

