import RouteEmit
import RouteScale

namespace SharpFlow.Choices
variable {n P : ℕ} (a : Choices n P)

def rendered : Grid :=
  let vs := (a.orderCost a.roster).1
  let m := vs.length
  fun i j =>
    let v := vs[i]?.getD default
    if v.job = j then work m n (a.power v) else 1

theorem rendered_eq (spectrum : a.fullSpectrum) :
    a.rendered = (a.routes spectrum).matrix := by
  have s : (a.orderCost a.roster).1 = a.ordered := (a.orderCost_spec a.roster).1
  funext i j
  have e : (a.ordered[i]?).getD default = a.record i := by
    rw [a.ordered_eq]
    by_cases hi : i < a.count
    · simp [List.getElem?_eq_getElem,hi]
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [record,hi]
  have len : a.ordered.length = a.count := by
    rw [a.ordered_eq,List.length_map,List.length_range]
  simp only [rendered,s,len,e]
  rfl

theorem size_cost (spectrum : a.fullSpectrum) {b : ℕ} (hm : a.count ≤ 2^(b*P)) :
    a.roster.length + a.emit.2 + a.emit.1.flatten.length ≤ 2^((2*b+1)*P) := by
  have h := (a.emit_spec spectrum).2
  have len : a.emit.1.flatten.length = a.count*n := by
    rw [(a.emit_spec spectrum).1,List.length_flatten]
    simp [List.map_map,Function.comp_def]
  have hn := Nat.mul_le_mul_left a.count (a.routes spectrum).n_le
  have z := Nat.pow_le_pow_left hm 2
  have hp := a.hp
  rw [a.roster_length,len]
  calc
    _ ≤ 2*a.count^2 := by rw [pow_two] at h ⊢; omega
    _ ≤ 2^P*(2^(b*P))^2 := Nat.mul_le_mul
      (show 2^1 ≤ (2:ℕ)^P from Nat.pow_le_pow_right (by decide) hp) z
    _ = _ := by rw [← pow_mul,← pow_add]; congr 1; ring
end SharpFlow.Choices

namespace SharpFlow.Tests
open FlowShop FlowShop.Game
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 640
variable {E X Y H S I J Ω Z U : Type}
  {t : ℕ} [Fact (t+1).Prime] [LinearOrder I] [Fintype I] [Fintype J] [DecidableEq J]
  [DecidableEq Y] [Fintype E] [Nonempty E] [Fintype X] [Fintype Y] [Fintype S] [Nonempty S]
  (G : Projection E X Y H S) (B : G.Encoding (ZMod (t+1)) I J)
  [Fintype Ω] [Nonempty Ω] [Fintype Z] [Nonempty Z] [Fintype U] [Nonempty U]
  (inner : Start G B × Ω → Z → Start G B × Ω)
  (outer : ∀ y, Base G B y × Paths (Start G B × Ω) Z t → U →
    Base G B y × Paths (Start G B × Ω) Z t)
  (f : Family (t+1) Ω)

omit [Fintype S] [Nonempty S] in
theorem machine_output {a b c : ℕ}
    (deg₁ : Fintype.card Z = 2^13) (deg₂ : Fintype.card U = 2^13)
    (edges : Fintype.card E ≤ 2^(a*(t+1)))
    (dim : (Nat.log 2 (t+1)+1) * (Fintype.card J+1 + 2*(Fintype.card (Slot B.o)+1))
      ≤ b*(t+1)) (seeds : Fintype.card Ω ≤ 2^(c*(t+1))) :
    let data := selected G B (maps G B) inner outer f
    let n := Fintype.card (Job G B (Start G B) Ω Z U)
    let r := reduction G B (maps G B) inner outer f
    data.rendered = r.matrix ∧
    data.emit.1 = (List.range data.count).map
      (fun i => (List.range n).map (r.matrix i)) ∧
    data.roster.length + data.emit.2 + data.emit.1.flatten.length ≤
      2^((2*(a+b+c+30)+1)*(t+1)) := by
  intro data n r
  have spectrum : data.fullSpectrum :=
    (table G B (maps G B) inner outer).spectrum (paths G B (maps G B) inner outer f)
  have size := (parameter_scale G B inner outer f deg₁ deg₂ edges dim seeds).1
  exact ⟨data.rendered_eq spectrum,(data.emit_spec spectrum).1,data.size_cost spectrum size⟩

end
end SharpFlow.Tests
#print axioms SharpFlow.Tests.machine_output
#print axioms SharpFlow.Choices.emit_spec
