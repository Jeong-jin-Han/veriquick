import VeriQuick.Complexity

open VeriQuick.TimeM
open VeriQuick.Complexity

namespace Algorithms.Binomial.Complexity

structure Input where
  n : Nat
  k : Nat

/-- The smaller of `k` and `n - k`: since `n.choose k = n.choose (n - k)`, only
that many factors are needed. It is `0` when `n < k`. -/
instance : Size Input where
  size x := min x.k (x.n - x.k)

/-- Linear bound in `min k (n - k)`. -/
def Bound (m : Nat) : Nat := m

/-- Instrumented binomial coefficient is `O(min k (n - k))`. -/
def complexity (impl : Nat → Nat → TimeM Nat) : Prop :=
  Asymptotic (fun (x : Input) => impl x.n x.k) (.some Bound)

end Algorithms.Binomial.Complexity
