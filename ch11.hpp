#ifndef CH11_HPP
#define CH11_HPP

template<typename I, typename P>
	requires ForwardIterator<I>
	  && UnaryPredicate<P>
	  && std::is_same_v<typename I::value_type, domain_t<P>>
struct partition_trivial
{
	P p;
	partition_trivial(const P& p) : p(p) { }
	pair<I, I> operator()(I i)
	{
	  return partition_stable_singleton<I, P>(i, p);
	}
};

template<typename Op>
	requires BinaryOperation<Op>
struct counter_machine
{
	typedef domain_t<Op> T;
	template<typename T> using pointer = T*;
	Op op;
	T z;
	T f[64];
	pointer<T> l;
	counter_machine(Op op, const domain_t<Op>& z)
	  : op(op), z(z), l(f) { }
	void operator()(const T& x)
	{
	  // Precondition: must not be called more than 2^64 - 1 times
	  T tmp = add_to_counter(f, l, op, x, z);
	  if (tmp != z) {
	    sink(l) = tmp;
	    l = successor(l);
	  }
	}
};

template<typename Op>
	requires BinaryOperation<Op>
struct transpose_operation
{
	Op op;
	transpose_operation(Op op) : op(op) { }
	typedef domain_t<Op> T;
	T operator()(const T& x, const T& y)
	{
	  return op(x, y);
	}
};

#endif

