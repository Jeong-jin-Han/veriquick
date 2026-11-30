import VeriQuick.Complexity

open VeriQuick.TimeM
open VeriQuick.Complexity

namespace Algorithms.Fibonacci.Complexity

structure Input where
  n : Nat

instance : Size Input where
  size x := x.n

/-- Logarithmic bound in the index `n`. -/
def Bound (n : Nat) : Nat := Nat.log2 n

/-- Instrumented Fibonacci is `O(log n)`. -/
def complexity (impl : Nat → TimeM Nat) : Prop :=
  Asymptotic (fun (x : Input) => impl x.n) (.some Bound)

end Algorithms.Fibonacci.Complexity
