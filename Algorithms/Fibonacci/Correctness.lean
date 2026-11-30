import Mathlib.Data.Nat.Fib.Basic

/-!
The Fibonacci numbers are defined by `F 0 = 0`, `F 1 = 1` and
`F (n + 2) = F n + F (n + 1)`. The specification is Mathlib's `Nat.fib`, which
satisfies these equations (`Nat.fib_zero`, `Nat.fib_one`, `Nat.fib_add_two`).
-/

namespace Algorithms.Fibonacci.Correctness

/-- An implementation is correct when it returns the `n`-th Fibonacci number for every `n`. -/
def Correct (impl : Nat → Nat) : Prop :=
  ∀ n, impl n = Nat.fib n

end Algorithms.Fibonacci.Correctness
