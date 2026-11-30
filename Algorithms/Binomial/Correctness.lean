import Mathlib.Data.Nat.Choose.Basic

/-!
The binomial coefficient `n.choose k` counts the `k`-element subsets of an
`n`-element set.

The specification is Mathlib's `Nat.choose`, which is total: for `n < k` there
is no such subset, so the result is `0`.
-/

namespace Algorithms.Binomial.Correctness

/-- An implementation is correct when it returns `n.choose k` for every `n` and
`k`, including `0` for `n < k`. -/
def Correct (impl : Nat → Nat → Nat) : Prop :=
  ∀ n k, impl n k = Nat.choose n k

end Algorithms.Binomial.Correctness
