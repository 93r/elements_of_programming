#ifndef CH08_HPP
#define CH08_HPP

template<typename S, typename I = typename S::iterator_type>
concept ForwardLinker =
	ForwardIterator<I>
	&& requires(S s, I i, I j) {
	  { s(i, j) } -> std::same_as<void>;
	  { successor(i) == j };
	};

template<typename S, typename I = typename S::iterator_type>
concept BackwardLinker =
	BidirectionalIterator<I>
	&& requires(S s, I i, I j) {
	  { s(i, j) } -> std::same_as<void>;
	  { predecessor(j) == i };
	};

template<typename S>
concept BidirectionalLinker =
	ForwardLinker<S> && BackwardLinker<S>;

template<typename I>
	requires ForwardIterator<I>
void advance_tail(I& t, I& f)
{
	// Precondition: successor(f) is defined
	t = f;
	f = successor(f);
}

template<typename S>
	requires ForwardLinker<S>
struct linker_to_tail {
	typedef typename S::iterator_type I;
	S set_link;
	linker_to_tail(const S& set_link) : set_link(set_link) { }
	void operator()(I& t, I& f)
	{
	  // Precondition: successor(f) is defined
	  set_link(t, f);
	  advance_tail(t, f);
	}
};

template<typename I, typename S>
	requires ForwardLinker<S>
	  && std::is_same_v<I, typename S::iterator_type>
struct linker_to_head {
	S set_link;
	linker_to_head(const S& set_link) : set_link(set_link) { }
	void operator()(I& h, I& f)
	{
	  // Precondition: successor(f) is defined
	  I tmp = successor(f); // the book says something but...
	  set_link(f, h);
	  h = f;
	  f = tmp;
	}
};

template<typename I, typename P>
	requires Readable<I>
	  && UnaryPredicate<P>
	  && std::is_same_v<typename I::value_type, domain_t<P>>
struct predicate_source
{
	P p;
	predicate_source(const P& p) : p(p) { }
	bool operator()(I i)
	{ return p(source(i)); }
};

template<typename I0, typename I1, typename R>
	requires Readable<I0> && Readable<I1>
	  && std::is_same_v<typename I0::value_type, typename I1::value_type>
	  && Relation<R>
	  && std::is_same_v<typename I0::value_type, domain_t<R>>
struct relation_source
{
	R r;
	relation_source(const R& r) : r(r) { }
	bool operator()(I0 i0, I1 i1)
	{ return r(source(i0), source(i1)); }
};

template<typename T>
concept LinkedBifurcateCoordinate =
	BifurcateCoordinate<T>
	&& requires(T i, T j) {
	  { set_left_successor(i, j) } -> std::same_as<void>;
	  {
	    set_left_successor(i, j),
	    left_successor(i) == j
	  } -> std::same_as<bool>;
	  { set_right_successor(i, j) } -> std::same_as<void>;
	  {
	    set_left_successor(i, j),
	    right_successor(i) == j
	  } -> std::same_as<bool>;
	};

template<typename T>
concept EmptyLinkedBifurcateCoordinate =
	LinkedBifurcateCoordinate<T>
	&& requires(T i) {
	  { empty(T{}) };
	  { empty(i) || !(empty(left_successor(i)) || empty(right_successor(i))) };
	  { empty(i)
	    || (
	      (has_left_successor(i) || empty(left_successor(i)))
		&&
	      (!has_left_successor(i) || !empty(left_successor(i)))
	    )
	  };
	  { empty(i)
	    || (
	      (has_right_successor(i) || empty(right_successor(i)))
		&&
	      (!has_right_successor(i) || !empty(right_successor(i)))
	    )
	  };
	};

template<typename T, typename N>
	requires std::integral<N>
struct counter
{
	N n;
	counter() : n{0} { }
	counter(N n) : n{n} { }
	void operator()(const T&) { n = successor(n); }
};

template<typename N, typename Proc>
	requires std::integral<N>
	  && Procedure<Proc>
	  && (arity_v<Proc> == 1)
struct phased_applicator
{
	N period;
	N phase;
	N n;
	// Invariant: n, phase elem (inc 0) (exc period)
	Proc proc;
	phased_applicator(N period, N phase, N n, Proc proc)
	  : period{period}, phase{phase}, n{n}, proc{proc}
	  { }
	void operator()(input_t<Proc, 0> x)
	{
	  if (x == phase) proc(x);
	  n = successor(n);
	  if (n == period) n = 0;
	}
};

#endif

