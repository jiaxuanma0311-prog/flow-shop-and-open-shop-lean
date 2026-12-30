import T2.GameChip
import T2.GameGateSize
namespace FinalT2.GamePaper
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work Net
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 6800
variable {M : Bundle} {P R J A Z : Type} {u q d : ℕ} [Fact q.Prime]
  [Fintype A] [Fintype R] [Fintype J] [Fintype P]
  [Nonempty A] [Nonempty R] [Nonempty J] [Nonempty P]
  (D : M.game.Decoder R J A Z) (num : A ≃ Fin (Fintype.card A))
  (move : ∀ y, D.compose.Incoming y → P → D.compose.Incoming y)

def lowered (q d : ℕ) [Fact q.Prime] : Bundle where
  E := P × ZMod q × J × M.E × R
  X := R × M.Y
  Y := (J × M.E × R) × ZMod q
  L := (M.E → J → A) × M.S
  S := ZMod q
  game := D.compose.reduced move (code num q d)

structure Row (q d : ℕ) [Fact q.Prime] (I C : Type) where
  net : M.E → R → Net I
  yes : I
  sym : C → I
  ref : J → ZMod q → ZMod q → I
  common : M.S ↪ (C → Bool)
  letter : ZMod q ↪ (ZMod q → Bool)
  sound : ∀ e seed z, (net e seed).Accept yes z →
    ∃ a s, D.sym e seed a = some s ∧ z ∘ sym = common s ∧
      ∀ j k, z ∘ ref j k = letter ((code num q d (a j)).eval k)
  complete : ∀ e seed a s, D.sym e seed a = some s →
    ∃ z, (net e seed).Accept yes z ∧ z ∘ sym = common s ∧
      ∀ j k, z ∘ ref j k = letter ((code num q d (a j)).eval k)

namespace Row
variable {I C : Type} {D num} (B : Row D num q d I C)
  (p : Addresses M ((u^8)^24))

def bank (x : R × M.Y) : Bank M.E I C (Fin ((u^8)^24)) where
  active e := M.game.right e = x.2
  addr := p.code
  disjoint e f he hf := p.inj e f (he.trans hf.symm)
  body e := B.net e x.1
  flag _ := B.yes
  wire _ i c := i = B.sym c

abbrev Edge (M : Bundle) (P R J : Type) (q : ℕ) := P × ZMod q × J × M.E × R

def src (D : M.game.Decoder R J A Z) (move : ∀ y, D.compose.Incoming y → P → D.compose.Incoming y) (e : Edge M P R J q) := D.compose.fromPort move e.2.2 e.1

abbrev Tape (u : ℕ) (I C : Type) := Bank.Tape I C (Fin ((u^8)^24))

def out (e : Edge M P R J q) (j : ZMod q) : Tape u I C :=
  some (.inr (p.code (src D move e).2.1,B.ref (src D move e).1 e.2.1 j))

theorem legal {x : R × M.Y} {v : Tape u I C → Bool}
    (valid : (B.bank p x).circuit.Accept none v) :
    ∃ a : (M.E → J → A) × M.S, (lowered D num move q d).game.valid x a ∧
      ∀ e : Edge M P R J q, (lowered D num move q d).game.left e = x →
        B.letter ((lowered D num move q d).game.proj e a) = v ∘ B.out move p e := by
  let z (e : M.E) := v ∘ (B.bank p x).loc e
  have read (e : M.E) (he : M.game.right e = x.2) :
      ∃ a s, D.sym e x.1 a = some s ∧
        (v ∘ Bank.shared) = B.common s ∧
        ∀ j k, z e ∘ B.ref j k = B.letter ((code num q d (a j)).eval k) := by
    obtain ⟨ok,copy⟩ := (B.bank p x).component valid (e:=e) he
    obtain ⟨a,s,hs,co,hc⟩ := B.sound e x.1 (z e) ok
    refine ⟨a,s,hs,?_,hc⟩
    exact (funext fun i => (copy (B.sym i) i rfl).symm).trans co
  choose! a s ok co out using read
  obtain ⟨e₀,he₀⟩ := M.game.onto x.2
  refine ⟨(a,s e₀),?_,?_⟩
  · intro e he
    have eq := B.common.injective ((co e he).symm.trans (co e₀ he₀))
    exact (ok e he).trans (congrArg some eq)
  · intro e he
    exact (out (src D move e).2.1 (congrArg Prod.snd he) (src D move e).1 e.2.1).symm


omit [Nonempty A] in
theorem realize (x : R × M.Y) (a : (M.E → J → A) × M.S)
    (va : (lowered D num move q d).game.valid x a) :
    ∃ v, (B.bank p x).circuit.Accept none v ∧
      ∀ e : Edge M P R J q, (lowered D num move q d).game.left e = x →
        v ∘ B.out move p e = B.letter ((lowered D num move q d).game.proj e a) := by
  have localRow (e : M.E) (he : M.game.right e = x.2) :
      ∃ z, (B.net e x.1).Accept B.yes z ∧ z ∘ B.sym = B.common a.2 ∧
        ∀ j k, z ∘ B.ref j k = B.letter ((code num q d (a.1 e j)).eval k) :=
    B.complete e x.1 (a.1 e) a.2 (va e he)
  choose! z ok co out using localRow
  refine ⟨(B.bank p x).assemble (B.common a.2) z, (B.bank p x).join ok ?_,?_⟩
  · intro e he i j eq
    change i = B.sym j at eq
    subst i
    exact congrFun (co e he) j
  · intro e he
    have hs : M.game.right (src D move e).2.1 = x.2 := congrArg Prod.snd he
    funext j
    exact ((B.bank p x).lookup _ z (e:=(src D move e).2.1) hs _).trans
      (congrFun (out _ hs (src D move e).1 e.2.1) j)

def presentation : (lowered D num move q d).game.Presentation (Tape u I C) (ZMod q) where
  defaultLabel := inferInstanceAs (Nonempty ((M.E → J → A) × M.S))
  net x := (B.bank p x).circuit
  o := none
  wires := B.out move p
  bits := B.letter
  relation x t := by
    constructor
    · rintro ⟨v,hv,h⟩
      obtain ⟨a,ha,eq⟩ := B.legal move p hv
      exact ⟨a,ha,fun e he => (eq e he).trans (h e he)⟩
    · rintro ⟨a,ha,h⟩
      obtain ⟨v,hv,eq⟩ := B.realize move p x a ha
      exact ⟨v,hv,fun e he => (eq e he).trans (h e he)⟩


def mask [Fintype I] [DecidableEq I] [DecidableEq M.Y] [Fintype C] [DecidableEq C]
    (x : R × M.Y) (m : ∀ e, Build.Mask (B.net e x.1)) : Build.Mask (B.bank p x).circuit := by
  letI := fun e => (m e).band
  letI := fun e => (m e).bnot
  letI := fun e => (m e).copy
  letI := fun e => (m e).one
  letI := fun e => (m e).zero
  constructor <;> intros <;> simp only [Net.Bank.circuit,bank] <;> infer_instance

#print axioms presentation
end Row
theorem tape_bound {a : ℕ} {I C : Type} [Fintype I] [Fintype C] (hu : 16 ≤ u) (ha : 225 ≤ a)
    (hi : Fintype.card I ≤ (u^8)^(a+1)) (hc : Fintype.card C ≤ (u^8)^18) :
    Fintype.card (Rows.Tape u I C) ≤ u^(9*a) := by
  have ht : 16 ≤ u^8 := hu.trans (Nat.le_self_pow (by decide) _)
  have pos : 0 < u^8 := by omega
  have lim := hc.trans (Nat.pow_le_pow_right pos (show 18 ≤ a+25 by omega))
  have sub := Nat.mul_le_mul_left ((u^8)^24) hi
  rw [←pow_add,show 24+(a+1)=a+25 by omega] at sub
  have b := Nat.mul_le_mul_left ((u^8)^(a+25)) ht
  rw [←pow_succ] at b
  have l : 1 ≤ (u^8)^(a+25) := Nat.pow_pos pos
  unfold Rows.Tape Net.Bank.Tape
  rw [Fintype.card_option,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  refine le_trans (le_trans (by omega) b) ?_
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)


end
end FinalT2.GamePaper
