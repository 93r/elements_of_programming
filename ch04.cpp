#include <concepts>

#include "ch01.hpp"
#include "ch02.hpp"
#include "ch03.hpp"
#include "ch04.hpp"

template<typename R>
	requires Relation<R>
const domain_t<R>& select_0_2(const domain_t<R>& a, const domain_t<R>& b, R r)
{
	// Precondition: weak_ordering(r)
	if (r(b, a)) return b;
	return a;
}

template<typename R>
	requires Relation<R>
const domain_t<R>& select_1_2(const domain_t<R>& a, const domain_t<R>& b, R r)
{
	// Precondition: weak_ordering(r)
	if (r(b, a)) return a;
	return b;
}

template<typename R>
	requires Relation<R>
const domain_t<R>& select_0_3(
  const domain_t<R>& a,
  const domain_t<R>& b,
  const domain_t<R>& c, R r)
{
	return select_0_2(select_0_2(a, b, r), c, r);
}

template<typename R>
	requires Relation<R>
const domain_t<R>& select_2_3(
  const domain_t<R>& a,
  const domain_t<R>& b,
  const domain_t<R>& c, R r)
{
	return select_1_2(select_1_2(a, b, r), c, r);
}

template<typename R>
	requires Relation<R>
const domain_t<R>& select_1_3_ab(
  const domain_t<R>& a,
  const domain_t<R>& b,
  const domain_t<R>& c, R r)
{
	if (!r(c, b)) return b; // a, b, c are sorted
	return select_1_2(a, c, r); // b is not the median
}

template<typename R>
	requires Relation<R>
const domain_t<R>& select_1_3(
  const domain_t<R>& a,
  const domain_t<R>& b,
  const domain_t<R>& c, R r)
{
	if (r(b, a)) return select_1_3_ab(b, a, c, r);
	return select_1_3_ab(a, b, c, r);
}

template<typename R>
	requires Relation<R>
const domain_t<R>& select_1_4_ab_cd(
  const domain_t<R>& a,
  const domain_t<R>& b,
  const domain_t<R>& c,
  const domain_t<R>& d, R r)
{
	if (r(c, a)) return select_0_2(a, d, r);
	return select_0_2(b, c, r);
}

template<typename R>
	requires Relation<R>
const domain_t<R>& select_1_4_ab(
  const domain_t<R>& a,
  const domain_t<R>& b,
  const domain_t<R>& c,
  const domain_t<R>& d, R r)
{
	if (r(d, c)) return select_1_4_ab_cd(a, b, d, c, r);
	return select_1_4_ab_cd(a, b, c, d, r);
}

template<typename R>
	requires Relation<R>
const domain_t<R>& select_1_4(
  const domain_t<R>& a,
  const domain_t<R>& b,
  const domain_t<R>& c,
  const domain_t<R>& d, R r)
{
	if (r(b, a)) return select_1_4_ab(b, a, c, d, r);
	return select_1_4_ab(a, b, c, d, r);
}

// Ex. 4.4
template<typename R>
	requires Relation<R>
const domain_t<R>& select_2_4(
  const domain_t<R>& a,
  const domain_t<R>& b,
  const domain_t<R>& c,
  const domain_t<R>& d, R r)
{
	if (r(c, b)) return select_1_4_ab(a, c, b, d, r);
	return select_1_4_ab(a, b, c, d, r);
}
// Ex. 4.4

template<bool strict, typename R>
	requires Relation<R>
struct compare_strict_or_reflexive;

template<typename R>
	requires Relation<R>
struct compare_strict_or_reflexive<true, R> // strict
{
	bool operator()(const domain_t<R>& a, const domain_t<R>& b, R r)
	{
	  return r(a, b);
	}
};

template<typename R>
	requires Relation<R>
struct compare_strict_or_reflexive<false, R> // reflexive
{
	bool operator()(const domain_t<R>& a, const domain_t<R>& b, R r)
	{
	  return !r(b, a); // complement_of_converse_r(a, b)
	}
};

template<int ia, int ib, typename R>
	requires Relation<R>
const domain_t<R>& select_0_2_csor(const domain_t<R>& a, const domain_t<R>& b, R r)
{
	compare_strict_or_reflexive<(ia < ib), R> cmp;
	if (cmp(b, a, r)) return b;
	return a;
}

template<int ia, int ib, int ic, int id, typename R>
	requires Relation<R>
const domain_t<R>& select_1_4_ab_cd_csor(
  const domain_t<R>& a,
  const domain_t<R>& b,
  const domain_t<R>& c,
  const domain_t<R>& d, R r)
{
	compare_strict_or_reflexive<(ia < ic), R> cmp;
	if (cmp(c, a, r)) return select_0_2_csor<ia,id>(a, d, r);
	return select_0_2_csor<ib,ic>(b, c, r);
}

template<int ia, int ib, int ic, int id, typename R>
	requires Relation<R>
const domain_t<R>& select_1_4_ab_csor(
  const domain_t<R>& a,
  const domain_t<R>& b,
  const domain_t<R>& c,
  const domain_t<R>& d, R r)
{
	compare_strict_or_reflexive<(ic < id), R> cmp;
	if (cmp(d, c, r))
	  return select_1_4_ab_cd_csor<ia,ib,id,ic>(a, b, d, c, r);
	return select_1_4_ab_cd_csor<ia,ib,ic,ic>(a, b, c, d, r);
}

template<int ia, int ib, int ic, int id, typename R>
	requires Relation<R>
const domain_t<R>& select_1_4_csor(
  const domain_t<R>& a,
  const domain_t<R>& b,
  const domain_t<R>& c,
  const domain_t<R>& d, R r)
{
	compare_strict_or_reflexive<(ia < ib), R> cmp;
	if (cmp(b, a, r))
	  return select_1_4_ab_csor<ib,ia,ic,id>(b, a, c, d, r);
	return select_1_4_ab_csor<ia,ib,ic,id>(a, b, c, d, r);
}

template<int ia, int ib, int ic, int id, int ie, typename R>
	requires Relation<R>
const domain_t<R>& select_2_5_ab_cd_csor(
  const domain_t<R>& a,
  const domain_t<R>& b,
  const domain_t<R>& c,
  const domain_t<R>& d,
  const domain_t<R>& e, R r)
{
	compare_strict_or_reflexive<(ia < ic), R> cmp;
	if (cmp(c, a, r))
	  return select_1_4_ab_csor<ia,ib,id,ie>(a, b, d, e, r);
	return select_1_4_ab_csor<ic,id,ib,ie>(c, d, b, e, r);
}

template<int ia, int ib, int ic, int id, int ie, typename R>
	requires Relation<R>
const domain_t<R>& select_2_5_ab_csor(
  const domain_t<R>& a,
  const domain_t<R>& b,
  const domain_t<R>& c,
  const domain_t<R>& d,
  const domain_t<R>& e, R r)
{
	compare_strict_or_reflexive<(ic < id), R> cmp;
	if (cmp(d, c, r))
	  return select_2_5_ab_cd_csor<ia,ib,ic,id,ie>(a, b, d, c, e, r);
	return select_2_5_ab_cd_csor<ia,ib,ic,id,ie>(a, b, c, d, e, r);
}

template<int ia, int ib, int ic, int id, int ie, typename R>
	requires Relation<R>
const domain_t<R>& select_2_5_csor(
  const domain_t<R>& a,
  const domain_t<R>& b,
  const domain_t<R>& c,
  const domain_t<R>& d,
  const domain_t<R>& e, R r)
{
	compare_strict_or_reflexive<(ia < ib), R> cmp;
	if (cmp(b, a, r))
	  return select_2_5_ab_csor<ib,ia,ic,id,ie>(b, a, c, d, e, r);
	return select_2_5_ab_csor<ia,ib,ic,id,ie>(a, b, c, d, e, r);
}

template<typename R>
	requires Relation<R>
const domain_t<R>& median_5(
  const domain_t<R>& a,
  const domain_t<R>& b,
  const domain_t<R>& c,
  const domain_t<R>& d,
  const domain_t<R>& e, R r)
{
	return select_2_5<1,2,3,4,5>(a, b, c, d, e, r);
}

int main()
{
}

