#ifndef CH10_CPP
#define CH10_CPP

// tag types
struct forward_iterator_tag { };
struct bidirectional_iterator_tag { };
struct indexed_iterator_tag { };
struct random_access_iterator_tag { };

template<typename T>
struct temporary_buffer {
	T* buf_p;
	std::size_t n;
	temporary_buffer(std::size_t n) : n{n}
	{
	  buf_p = new T[n];
	}
	~temporary_buffer()
	{
	  delete[] buf_p;
	}
};

template<typename T>
T* begin(const temporary_buffer<T>& buf)
{
	return buf.buf_p;
}

template<typename T>
std::size_t size(const temporary_buffer<T>& buf)
{
	return buf.n;
}

#endif

