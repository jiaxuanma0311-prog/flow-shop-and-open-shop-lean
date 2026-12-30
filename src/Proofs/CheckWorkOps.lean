import EliminateNet

namespace SharpFlow.Advice.Eliminate.CheckWork

def total (n : Nat) (f : Nat → Nat) : Nat := (List.ofFn fun j : Fin n => f j.val).sum
def input (x : Bits) (j : Nat) : Nat := if atBit x j then 1 else 0
/-- One materialized vector per layer. No recursive call in the inner loops. -/
def layers (m : Nat) (init : Nat → Nat) (c : Nat → Nat → Nat → Nat) : Nat → List Nat
  | 0 => List.ofFn fun q : Fin m => init q
  | k+1 =>
    let v := layers m init c k
    List.ofFn fun q : Fin m => total m fun j => c k q j * v[j]?.getD 0

def product (n m : Nat) (init : Nat → Nat) (c : Nat → Nat → Nat → Nat) (out : Nat → Nat) : Nat :=
  let v := layers m init c n
  total m fun j => out j * v[j]?.getD 0

end SharpFlow.Advice.Eliminate.CheckWork
