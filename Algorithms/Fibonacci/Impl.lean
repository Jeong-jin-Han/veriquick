import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Ring
import VeriQuick.Instrumentation
import Algorithms.Fibonacci.Correctness
import Algorithms.Fibonacci.Complexity

/-!
Fibonacci numbers by fast doubling. Each call halves `n` and does a constant
number of arithmetic operations, so computing `F n` takes `O(log n)` ticks.
-/

open VeriQuick.TimeM
open VeriQuick.Complexity
open Algorithms.Fibonacci.Correctness
open Algorithms.Fibonacci.Complexity

namespace Algorithms.Fibonacci.Impl

/-- The lowest bit of `n`: `1` if `n` is odd, `0` otherwise. It is a separate
function, as in `ModExp`, because `#instrument` fails on an inline parity test
such as `n % 2 = 0`. -/
def lowBit (n : Nat) : Nat := n % 2

#instrument lowBit as lowBit_timed

/-- One doubling step. With `m = n / 2` and `pair = (F m, F (m + 1))`, it returns
`(F n, F (n + 1))`, using `F (2 * m) = F m * (2 * F (m + 1) - F m)` and
`F (2 * m + 1) = F m ^ 2 + F (m + 1) ^ 2`. It is a separate function because
`#instrument` fails to prove value preservation when `fibPair` uses its
recursive result several times in its own body. -/
def double (n : Nat) (pair : Nat × Nat) : Nat × Nat :=
  let fibEven := pair.1 * (2 * pair.2 - pair.1) -- F (2 * m)
  let fibOdd := pair.1 * pair.1 + pair.2 * pair.2 -- F (2 * m + 1)
  if lowBit n = 1 then (fibOdd, fibEven + fibOdd) else (fibEven, fibOdd)

#instrument double as double_timed

/-- Fast doubling: `fibPair n = (F n, F (n + 1))`, halving `n` at each call. -/
def fibPair (n : Nat) : Nat × Nat :=
  if _h : n = 0 then (0, 1) else double n (fibPair (n / 2))
termination_by n

#instrument fibPair as fibPair_timed

/-- The `n`-th Fibonacci number by fast doubling. -/
def fib (n : Nat) : Nat := (fibPair n).1

#instrument fib as fib_timed

#eval fib 10 -- 55
#eval fib 100 -- 354224848179261915075

/-- The doubling step is correct: from `(F m, F (m + 1))` with `m = n / 2` it
returns `(F n, F (n + 1))`. -/
theorem double_eq (n : Nat) :
    double n (Nat.fib (n / 2), Nat.fib (n / 2 + 1)) = (Nat.fib n, Nat.fib (n + 1)) := by
  unfold double lowBit
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · -- `n = 2 * m`: the pair is `(F (2 * m), F (2 * m + 1))`.
    have h1 : 2 * m / 2 = m := by omega
    have h2 : ¬ (2 * m % 2 = 1) := by omega
    simp only [h1, h2, ite_false, Prod.mk.injEq]
    constructor
    · rw [Nat.fib_two_mul]
    · rw [Nat.fib_two_mul_add_one]; ring
  · -- `n = 2 * m + 1`: the pair is `(F (2 * m + 1), F (2 * m) + F (2 * m + 1))`,
    -- that is, `(F (2 * m + 1), F (2 * m + 2))`.
    have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : (2 * m + 1) % 2 = 1 := by omega
    simp only [h1, h2, ite_true, Prod.mk.injEq]
    constructor
    · rw [Nat.fib_two_mul_add_one]; ring
    · rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, Nat.fib_add_two, Nat.fib_two_mul,
        Nat.fib_two_mul_add_one]; ring

/-- `fibPair n` is the pair of consecutive Fibonacci numbers `(F n, F (n + 1))`. -/
theorem fibPair_eq (n : Nat) : fibPair n = (Nat.fib n, Nat.fib (n + 1)) := by
  fun_induction fibPair n with
  | case1 => simp
  | case2 n h ih => rw [ih, double_eq]

theorem fib_correct : Correct fib := by
  intro n
  simp [fib, fibPair_eq]

/-- A doubling step costs 19 ticks for an even `n` and 20 for an odd `n`. -/
theorem double_timed_cost (n : Nat) (pair : Nat × Nat) :
    (double_timed n pair).cost = 19 + lowBit n := by
  have hlow : lowBit_timed n = (lowBit n, 2) := rfl
  by_cases h : lowBit n = 1
  · simp +arith only [double_timed, TimeM.cost, TimeM.step, bind, TimeM.tick, TimeM.seq,
      TimeM.done, VeriQuick.Instrumentation.natEq, hlow, h, decide_true]
    rfl
  · simp +arith only [double_timed, TimeM.cost, TimeM.step, bind, TimeM.tick, TimeM.seq,
      TimeM.done, VeriQuick.Instrumentation.natEq, hlow, h, decide_false]
    have h0 : lowBit n = 0 := by unfold lowBit at h ⊢; omega
    rw [h0]
    rfl

/-- `fibPair 0` costs four ticks. -/
theorem fibPair_timed_zero : (fibPair_timed 0).cost = 4 := by
  rw [fibPair_timed_eq_def]
  rfl

/-- A call on `n ≠ 0` costs the recursive call on `n / 2`, one doubling step,
and four ticks of its own. -/
theorem fibPair_timed_step (n : Nat) (h : n ≠ 0) :
    (fibPair_timed n).cost =
      (fibPair_timed (n / 2)).cost + (double_timed n (fibPair (n / 2))).cost + 4 := by
  rw [fibPair_timed_eq_def]
  simp +arith only [TimeM.cost, TimeM.step, bind, TimeM.tick, VeriQuick.Instrumentation.WF.seqEq,
    TimeM.done, VeriQuick.Instrumentation.natEq, h, decide_false, Bool.false_eq_true, ↓reduceDIte,
    VeriQuick.Instrumentation.WF.fst_certified]
  rw [Nat.add_comm]
  rfl

/-- Each call costs at most 24 ticks and halves `n`, so there are
`Nat.log2 n + 1` calls for `n > 0`. -/
theorem fibPair_timed_bound (n : Nat) :
    (fibPair_timed n).cost ≤ 24 * (Nat.log2 n + 1) + 4 := by
  -- Halving either reaches zero or lowers `Nat.log2` by one.
  have hlog (n : Nat) : n / 2 = 0 ∨ Nat.log2 n = Nat.log2 (n / 2) + 1 := by
    by_cases h2 : 2 ≤ n
    · exact .inr (by rw [Nat.log2_def]; simp only [h2, ↓reduceIte])
    · exact .inl (by omega)
  fun_induction fibPair n with
  | case1 => rw [fibPair_timed_zero]; omega
  | case2 n h ih =>
    have hb : lowBit n ≤ 1 := by unfold lowBit; omega
    rw [fibPair_timed_step n h, double_timed_cost]
    rcases hlog n with he | he
    · rw [he, fibPair_timed_zero]; omega
    · omega

/-- `fib` adds two ticks on top of `fibPair`: its own call and taking the first component. -/
theorem fib_timed_cost (n : Nat) : (fib_timed n).cost = (fibPair_timed n).cost + 2 := by
  simp only [fib_timed, TimeM.cost, TimeM.snd_step, TimeM.snd_seq, TimeM.snd_done]

/-- The explicit `O(log n)` bound. -/
theorem fib_timed_bound (n : Nat) : (fib_timed n).cost ≤ 24 * (Nat.log2 n + 1) + 6 := by
  have h := fibPair_timed_bound n
  rw [fib_timed_cost]
  omega

#eval (fib_timed 100).cost -- 170

/-- For `n ≥ 2`, `Nat.log2 n ≥ 1` absorbs the additive constants. -/
theorem fib_complexity : complexity fib_timed := by
  refine ⟨54, 2, by decide, ?_⟩
  rintro ⟨n⟩
  dsimp only [Size.size, Bound]
  intro hn
  have hlog : 1 ≤ Nat.log2 n :=
    (Nat.le_log2 (by omega)).2 (by simpa only [Nat.pow_one] using hn)
  have h := fib_timed_bound n
  omega

end Algorithms.Fibonacci.Impl
