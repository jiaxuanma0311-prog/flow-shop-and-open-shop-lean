import GamePolyShift
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots
namespace Weights
variable {L : Class} {m : Native L}

def inverse (q x : ℕ) :=
  (((List.range q).map (fun i => W.nat (x*i%q))).idxOf (.nat 1))

theorem inverse_poly {u v : W → W} (q : m.poly u) (x : m.poly v) :
    m.poly (fun w => .nat (inverse (u w).list.length (v w).num)) := by
  have t := m.map (ids_poly q) (m.mod (m.mul (pre x) (m.right m.identity)) (pre (m.len q)))
  have y := m.pos (m.const (.nat 1)) t
  simp only [ids_list,list_seq,List.map_map,Function.comp_def,Sparse.pref,Sparse.suff,W.num] at y
  exact y

theorem field_val {q : ℕ} [NeZero q] (i : ZMod q) :
    idx (Work.Index.field q) i = i.val := by
  apply idx_eq
  have e := Rank.entry (Work.Index.fin q) ((ZMod.finEquiv q).symm i)
  rw [idx_fin] at e
  have k : ((ZMod.finEquiv q).symm i).val = i.val := by
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  rw [k] at e
  rw [Work.Index.field,Work.Index.via,List.getElem?_map,e]
  simp

theorem inverse_ok {q : ℕ} [Fact q.Prime] (x : ZMod q) (hx : x ≠ 0) :
    inverse q x.val = (x⁻¹).val := by
  let f := fun i : ZMod q => W.nat (x*i).val
  have inj : Function.Injective f := by
    intro i j h
    exact mul_left_cancel₀ hx ((ZMod.val_injective q) (W.nat.inj h))
  have h := Book.locate (Work.Index.field q) inj x⁻¹
  rw [field_val] at h
  have v : f x⁻¹ = .nat 1 := by simp [f,hx,ZMod.val_one]
  have t : tab (Work.Index.field q) f = nums q (fun i => W.nat (x.val*i%q)) := by
    have p := nums_tab (Work.Index.field q) (fun i => W.nat (x.val*i%q)) f (by
      intro i
      rw [field_val]
      exact congrArg W.nat (ZMod.val_mul x i).symm)
    rw [Work.Index.size,ZMod.card] at p
    exact p.symm
  rw [v,t,nums,list_seq] at h
  exact h

def term (q x i j : ℕ) :=
  if i = j then 1 else (x+q-j)*inverse q (i+q-j)

theorem term_poly {Q X I J : W → W} (q : m.poly Q) (x : m.poly X)
    (i : m.poly I) (j : m.poly J) :
    m.poly (fun w => .nat (term (Q w).list.length (X w).num (I w).num (J w).num)) := by
  have o := m.const (.nat 0)
  have a := m.sub (m.add x (m.len q)) j
  have b := m.sub (m.add i (m.len q)) j
  have v := m.branch (m.eq (m.add i o) (m.add j o)) (m.const (.nat 1))
    (m.mul a (inverse_poly q b))
  refine native_congr v ?_
  intro w
  simp only [W.num,W.ok,decide_eq_true_eq,W.nat.injEq,Nat.add_zero,term]
  rw [apply_ite W.nat]

theorem inv_cast {q y : ℕ} [Fact q.Prime] (x : ZMod q) (h : x ≠ 0)
    (e : (y : ZMod q) = x) : (inverse q y : ZMod q) = x⁻¹ := by
  have t : y%q = x.val := (ZMod.val_natCast q y).symm.trans (congrArg ZMod.val e)
  have d : inverse q y = inverse q x.val := by
    unfold inverse
    congr 2
    funext i
    rw [←t,Nat.mod_mul_mod]
  rw [d,inverse_ok x h,ZMod.natCast_zmod_val]

theorem term_cast {q i j : ℕ} [Fact q.Prime] (x : ZMod q)
    (hi : i < q) (hj : j < q) (ne : i ≠ j) :
    (term q x.val i j : ZMod q) = (x-j)/((i:ZMod q)-j) := by
  have hx : ((x.val+q-j : ℕ) : ZMod q) = x-j := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,add_zero,ZMod.natCast_zmod_val]
  have hy : ((i+q-j : ℕ) : ZMod q) = (i:ZMod q)-j := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,add_zero]
  have hz : (i:ZMod q)-j ≠ 0 := by
    intro eq
    have h := congrArg ZMod.val (sub_eq_zero.mp eq)
    rw [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] at h
    exact ne h
  rw [term,if_neg ne,Nat.cast_mul,hx,inv_cast _ hz hy,div_eq_mul_inv]

end Weights

end SharpFlow.Advice.Eliminate.GamePoly
