import GapGameWorkBuildTable
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build.Table
open Classical NAND SharpFlow.Advice.Eliminate.Net
variable {M : Bundle} {T a : ℕ} {P : Tight M T a} {x : M.X} {K : Type} [Fintype K]
    (d : Table P x K) {l : ℕ}

theorem lookup_size (p : P.Position x) (f : M.S × Bool → Bool) :
    (d.lookup p f).size ≤ Fintype.card (M.S × Bool) * (Fintype.card K * 13 + 6) := by
  have h (s : M.S × Bool) : (d.equals p s).size ≤ Fintype.card K * 13 := by
    rw [equals,←d.columns.size]
    refine (meet_size _ _ _ (m:=9) ?_).trans (Nat.mul_le_mul_left _ (by decide))
    intro j
    rw [compare_size]
    simp [size]
  rw [lookup,←d.symbols.size]
  refine (any_size _ _ _ (m:=Fintype.card K*13+3) ?_).trans le_rfl
  intro s
  rw [size_conj]
  have := h s
  simp only [size]
  omega

variable (big : Fintype.card (M.S × Bool) * (Fintype.card K*13+6) ≤ l)
include big

theorem copy_size (p : P.Position x) :
    (d.copy p).size ≤ Fintype.card P.J * (4*l+13) + 1 := by
  rw [copy,←d.old.size]
  refine (meet_size _ _ _ (m:=4*l+9) ?_).trans ?_
  · intro j
    rw [compare_size,output]
    have h := (d.lookup_size p (fun s => P.net.bits s.1 j)).trans big
    have t := (d.lookup_size (p.1,P.net.o) (fun s => P.net.bits s.1 j)).trans big
    omega
  exact (Nat.mul_le_mul_left _ (by omega : 4*l+9+2 ≤ 4*l+13)).trans (Nat.le_succ _)

theorem clause_size (anchor : Tight.Old M x) (t : P.toCompact.Slots x) :
    (d.active anchor t).size ≤ 6*l+13 := by
  have w (i : P.I) : (d.witness anchor i).size ≤ l :=
    (d.lookup_size _ _).trans big
  have out (e : Tight.Old M x) (j : P.J) : (d.output e j).size ≤ l :=
    (d.lookup_size _ _).trans big
  unfold active
  split
  · rcases t with (⟨i,j,k⟩|⟨i,j⟩|⟨i,j⟩|i|i|⟨e,j,i⟩) <;>
      simp only [clause,compare_size,size_conj,size_neg,size]
    · have := w i;have := w j;have := w k;omega
    · have := w i;have := w j;omega
    · have := w i;have := w j;omega
    · have := w i;omega
    · have := w i;omega
    · have := w i;have := out e j;omega
  simp [size]

theorem budget (anchor : Tight.Old M x) :
    (d.emit anchor).size ≤
       Fintype.card (P.Position x)*(Fintype.card P.J*(4*l+13)+5)+1+
        (Fintype.card (P.toCompact.Slots x)*(6*l+17)+1)+2 := by
  rw [emit,size_conj,←d.points.size,←d.slots.size]
  have cp := meet_size (.inl true) d.copy d.points.items (d.copy_size big)
  have st := meet_size (.inl true) (d.active anchor) d.slots.items (d.clause_size big anchor)
  have e := Nat.mul_le_mul_left d.points.items.length
    (show Fintype.card P.J * (4*l+13)+1+2 ≤ Fintype.card P.J * (4*l+13)+5 by omega)
  have r := Nat.mul_le_mul_left d.slots.items.length (show 6*l+13+2 ≤ 6*l+17 by omega)
  omega

omit big in
theorem emit_size (ht : 16 ≤ T) (ha : 225 ≤ a) (hk : Fintype.card K ≤ T^10)
    (anchor : Tight.Old M x) : (d.emit anchor).size ≤ T^(28*a+40) := by
  have u : 0 < T := by omega
  have one (k : ℕ) : 1 ≤ T^k := Nat.pow_pos u
  have small (k : ℕ) : 13*(T^k) + 6 ≤ T^(k+2) := by
    have big : 256 ≤ T^2 := Nat.pow_le_pow_left ht 2
    rw [pow_add]
    exact le_trans (by have := one k; omega) (Nat.mul_le_mul_left _ big)
  have big : Fintype.card (M.S × Bool) * (Fintype.card K * 13 + 6) ≤ T^22 := by
    rw [show 22 = 10+(10+2) by rfl,pow_add]
    exact Nat.mul_le_mul (P.alphabet (by omega)) ((show _ ≤ 13*T^10+6 by omega).trans (small _))
  refine (d.budget big anchor).trans ?_
  have bound₁ : Fintype.card P.J * (4*T^22+13)+5 ≤ T^35 := by
    have v : 4*T^22+13 ≤ T^(22+2) := by
      have := one 22
      have hs := small 22
      omega
    have v' := Nat.mul_le_mul P.pins v
    rw [←pow_add] at v'
    change _ ≤ T^33 at v'
    exact (show _ ≤ 13*T^33+6 by omega).trans (small 33)
  have bound₂ : 6*T^22+17 ≤ T^35 := by
    have b : 2 ≤ T^22 := le_trans (by omega : 2 ≤ T) (Nat.le_self_pow (by decide) _)
    have c := small 22
    exact le_trans (by omega) (Nat.pow_le_pow_right u (by decide : 22+2 ≤ 35))
  have deg := (P.coords x (by omega)).trans (Nat.pow_le_pow_right u (by omega : 18*a ≤ 28*a))
  have a₁ := Nat.mul_le_mul deg bound₁
  have a₂ := Nat.mul_le_mul (P.toCompact.records x ht (by omega)) bound₂
  rw [←pow_add] at a₁ a₂
  have h₀ := small (28*a+35)
  exact le_trans (by omega) (Nat.pow_le_pow_right u (by omega : 28*a+35+2 ≤ 28*a+40))


#print axioms emit_size
end FlowShop.Game.Projection.Bundle.Apply.Work.Build.Table

