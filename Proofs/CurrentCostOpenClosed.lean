import CurrentCostOpenNative
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

namespace Registers

theorem Poly.bound {f} (p : Poly f) : ∃ c d : Nat, ∀ x, f x ≤ c*(x+1)^d := by
  induction p with
  | lit k => exact ⟨k,0,by intro x; simp⟩
  | arg => exact ⟨1,1,by intro x; simp⟩
  | add _ _ i j =>
    obtain ⟨a,b,h⟩ := i
    obtain ⟨c,d,g⟩ := j
    refine ⟨a+c,b+d,?_⟩
    intro x
    rw [Nat.add_mul]
    exact Nat.add_le_add
      ((h x).trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by omega) (by omega))))
      ((g x).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) (by omega))))
  | mul _ _ i j =>
    obtain ⟨a,b,h⟩ := i
    obtain ⟨c,d,g⟩ := j
    refine ⟨a*c,b+d,?_⟩
    intro x
    rw [Nat.pow_add,Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul (h x) (g x)
  | @plug f g _ _ i j =>
    obtain ⟨a,b,h⟩ := i
    obtain ⟨c,d,u⟩ := j
    refine ⟨a*(c+1)^b,d*b,?_⟩
    intro x
    have H : g x + 1 ≤ (c+1)*(x+1)^d := by
      rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add (u x) (Nat.one_le_pow d _ (by omega))
    refine (h _).trans ?_
    rw [Nat.pow_mul,Nat.mul_assoc,← Nat.mul_pow]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left H b)

/-- Total binary length in the evaluation tree controls work for the
generic scans. There are no more expression calls than this total,
and every record supplied to a call has at most this many bits. -/
theorem fixed_size (p : Algorithm) :
    ∃ c d : Nat, ∀ x : W, (p.eval x).mass ≤ p.steps x ∧ p.steps x ≤ c*(x.mass+1)^d := by
  obtain ⟨_,p1,u⟩ := size_control p
  obtain ⟨c,d,b⟩ := p1.bound
  exact ⟨c,d,fun x => ⟨(u x).1,(u x).2.trans (b _)⟩⟩

theorem uniform_reduction :
    ∃ prog : Algorithm, (∃ c d : Nat, ∀ x, prog.steps x ≤ c*(x.mass+1)^d) ∧
      ∀ xs, ∃ (d : Nat) (Q : Array2 d), d ≤ 5781*(2*xs.length+1) ∧ FiniteBalanced Q ∧
        prog.eval (formula xs) = codeDense (rows Q) ∧
        (SAT xs → Opt Q 6) ∧ (¬SAT xs → Opt Q 8) := by
  obtain ⟨c,d,b⟩ := fixed_size compiler
  refine ⟨compiler,⟨c,d,fun x => (b x).2⟩,?_⟩
  intro xs
  obtain ⟨u,Q,dim,bal,e,_,yes,no⟩ := compiled_gap xs
  exact ⟨u,Q,dim,bal,e,yes,no⟩

variable {D NP : Class} {m : Native D}

/-- Karp-reduction endpoint. Only the usual three-CNF source and closure
under standard binary word and finite array operations are needed. -/
theorem native_hard (hard : ∀ L ∈ NP, ∃ f, m.poly f ∧ ∀ x,
    ∃ xs, f (bits x) = formula xs ∧ (L x ↔ SAT xs)) :
    ∀ L ∈ NP, ∃ f, m.poly f ∧ ∀ x, ∃ (d : Nat) (Q : Array2 d),
      FiniteBalanced Q ∧ f (bits x) = codeDense (rows Q) ∧
      (L x → Opt Q 6) ∧ (¬L x → Opt Q 8) :=
  np_hard (m:=m.standard) (NP:=NP) hard

theorem native_distinguish (hard : ∀ L ∈ NP, ∃ f, m.poly f ∧ ∀ x,
    ∃ xs, f (bits x) = formula xs ∧ (L x ↔ SAT xs))
    (incl : D ⊆ NP) (sep : D ≠ NP) :
    ¬∃ j, m.poly j ∧ SolvesGap j :=
  distinguish (m:=m.standard) hard incl sep

theorem native_ratio (hard : ∀ L ∈ NP, ∃ f, m.poly f ∧ ∀ x,
    ∃ xs, f (bits x) = formula xs ∧ (L x ↔ SAT xs))
    (incl : D ⊆ NP) (sep : D ≠ NP) {ρ : ℝ} (lt : ρ < 4/3) :
    ¬∃ s, m.poly s ∧ approx ρ s :=
  inapproximable (m:=m.standard) hard incl sep lt

#print axioms uniform_reduction
#print axioms native_hard
#print axioms native_distinguish
#print axioms native_ratio

end Registers
end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
