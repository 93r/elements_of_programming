template<typename T>
	requires TotallyOrdered<T>
struct less
{
	bool operator()(const T& x, const T& y)
	{
	  return x < y;
	}
};

