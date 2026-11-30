import VeriQuick.Instrumentation
import Mathlib.Data.Nat.Choose.Basic
import Algorithms.Binomial.Correctness
import Algorithms.Binomial.Complexity

/-!
Binomial coefficient by the multiplicative formula.

`n.choose (k + 1) * (k + 1) = n.choose k * (n - k)`, so from `n.choose 0 = 1`
each step multiplies in one factor and divides exactly. Since
`n.choose k = n.choose (n - k)`, only `min k (n - k)` steps are needed.
-/

open VeriQuick.TimeM
open VeriQuick.Complexity
open Algorithms.Binomial.Correctness
open Algorithms.Binomial.Complexity

namespace Algorithms.Binomial.Impl

/-- `n.choose k`, one factor at a time. The division is exact, since the
dividend `n.choose k * (n - k)` equals `n.choose (k + 1) * (k + 1)`. -/
def chooseUp (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => chooseUp n k * (n - k) / (k + 1)

#instrument chooseUp as chooseUp_timed

/-- `Nat.ble`, wrapped so that `#instrument choose` succeeds. With an inline
`k ≤ n`, `simp` rewrites the negated guard to `n < k`, and the generated
value-preservation proof can no longer decide `k ≤ n`. -/
def natBle (a b : Nat) : Bool := Nat.ble a b

#instrument natBle as natBle_timed

/-- `0` for `n < k`, otherwise `chooseUp` on the smaller of `k` and `n - k`.
It returns `Nat.zero` rather than the literal `0`: with the literal, the
generated value-preservation proof gets stuck. -/
def choose (n k : Nat) : Nat :=
  if natBle k n then
    if natBle k (n - k) then chooseUp n k else chooseUp n (n - k)
  else Nat.zero

#instrument choose as choose_timed

#eval choose 5 2 -- 10
#eval choose 2 5 -- 0
#eval choose 30 15 -- 155117520

#eval choose_timed 10 3 -- (120, 28): three factors
#eval choose_timed 10 8 -- (45, 23): two factors, by symmetry
#eval choose_timed 3 5 -- (0, 5)

/-! ## Correctness -/

/-- `chooseUp` computes `n.choose k`; each step is `Nat.choose_succ_right_eq`. -/
theorem chooseUp_eq (n k : Nat) : chooseUp n k = n.choose k := by
  induction k with
  | zero => simp [chooseUp]
  | succ k ih =>
    rw [chooseUp, ih]
    exact Nat.div_eq_of_eq_mul_left (Nat.succ_pos k) (Nat.choose_succ_right_eq n k).symm

theorem natBle_eq (a b : Nat) : natBle a b = decide (a ≤ b) :=
  Bool.eq_iff_iff.2 (by simp [natBle])

theorem choose_correct : Correct choose := by
  intro n k
  unfold choose
  split_ifs <;> simp_all [natBle_eq, chooseUp_eq, Nat.choose_eq_zero_of_lt, Nat.choose_symm]

/-! ## Time complexity -/

/-- Each factor costs six ticks. The base case costs two. -/
theorem chooseUp_timed_cost (n k : Nat) : (chooseUp_timed n k).cost = 6 * k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [TimeM.cost] at ih ⊢
    simp [chooseUp_timed, ih]
    omega

/-- Six ticks per factor plus at most eleven. The case `n < k` costs five ticks,
the direct branch `6 * k + 10`, and the symmetric branch `6 * (n - k) + 11`, one
more for computing `n - k`. -/
theorem choose_timed_bound (n k : Nat) :
    (choose_timed n k).cost ≤ 6 * min k (n - k) + 11 := by
  have bleCost (a b : Nat) : (natBle_timed a b).2 = 2 := rfl
  have upCost := chooseUp_timed_cost n
  simp only [TimeM.cost] at upCost ⊢
  rw [Nat.min_def]
  cases fits : natBle k n <;> cases direct : natBle k (n - k) <;>
    simp [choose_timed, -TimeM.done, natBle_timed_value, bleCost, upCost, fits, direct] <;>
    simp [natBle_eq] at fits direct <;> split <;> omega

/-- With `m = min k (n - k) ≥ 1`, `6 * m + 11 ≤ 17 * m`. -/
theorem choose_complexity : complexity choose_timed := by
  refine ⟨17, 1, by decide, ?_⟩
  rintro ⟨n, k⟩
  dsimp only [Size.size, Bound]
  intro nonzero
  have costBound := choose_timed_bound n k
  omega

end Algorithms.Binomial.Impl
