import GapGameBank

namespace FlowShop.Game.Projection.Bundle
open Classical Net
noncomputable section
variable {M : Bundle} {u b h : ℕ} (r : M.Input u b h) (hu : 16 ≤ u)

/-- A single row is independent of the regular graph, the other incoming
    edges, and the required common symbol at a composed vertex. -/
structure Rows (I C J : Type) where
  net : M.E → r.R → Net I
  yes : I
  sym : C → I
  ref : r.J → ZMod r.q → J → I
  common : M.S ↪ (C → Bool)
  letter : ZMod r.q ↪ (J → Bool)
  sound : ∀ e seed z, (net e seed).Accept yes z →
    ∃ a s, r.D.sym e seed a = some s ∧ z ∘ sym = common s ∧
      ∀ j k, z ∘ ref j k = letter (((r.coding hu).code (a j)).eval k)
  complete : ∀ e seed a s, r.D.sym e seed a = some s →
    ∃ z, (net e seed).Accept yes z ∧ z ∘ sym = common s ∧
      ∀ j k, z ∘ ref j k = letter (((r.coding hu).code (a j)).eval k)

structure Addresses (M : Bundle) (t : ℕ) where
  code : M.E → Fin t
  inj : ∀ e f, M.game.right e = M.game.right f → code e = code f → e = f

theorem addresses {t : ℕ} (hl : M.game.LocalSizes t b) :
    Nonempty (Addresses M (t^24)) := by
  let ix (y : M.Y) : M.game.Incoming y ↪ Fin (t^24) :=
    (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hl.2 y)).some
  refine ⟨fun e => ix (M.game.right e) (M.game.home e),?_⟩
  intro e f he
  have eq : ix (M.game.right f) ⟨f,rfl⟩ = ix (M.game.right e) ⟨f,he.symm⟩ := by
    generalize M.game.right e = x at *
    subst x
    rfl
  change ix (M.game.right e) ⟨e,rfl⟩ = ix (M.game.right f) ⟨f,rfl⟩ → _
  rw [eq]
  exact fun hh => congrArg Subtype.val ((ix (M.game.right e)).injective hh)

namespace Rows
variable {I C J : Type} {r hu} (B : Rows r hu I C J) (p : Addresses M ((u^8)^24))

def bank (x : r.R × M.Y) : Bank M.E I C (Fin ((u^8)^24)) where
  active e := M.game.right e = x.2
  addr := p.code
  disjoint e f he hf := p.inj e f (he.trans hf.symm)
  body e := B.net e x.1
  flag _ := B.yes
  wire _ i c := i = B.sym c

abbrev Edge (r : M.Input u b h) := Port u × ZMod r.q × r.J × M.E × r.R

def src (e : Edge r) := r.D.compose.fromPort r.step e.2.2 e.1

abbrev Tape (u : ℕ) (I C : Type) := Bank.Tape I C (Fin ((u^8)^24))

def out (e : Edge r) (j : J) : Tape u I C :=
  some (.inr (p.code (src e).2.1,B.ref (src e).1 e.2.1 j))

theorem legal {x : r.R × M.Y} {v : Tape u I C → Bool}
    (valid : (B.bank p x).circuit.Accept none v) :
    ∃ a : (M.E → r.J → r.A) × M.S, (r.next hu).game.valid x a ∧
      ∀ e : Edge r, (r.next hu).game.left e = x →
        B.letter ((r.next hu).game.proj e a) = v ∘ B.out p e := by
  let z (e : M.E) := v ∘ (B.bank p x).loc e
  have read (e : M.E) (he : M.game.right e = x.2) :
      ∃ a s, r.D.sym e x.1 a = some s ∧
        (v ∘ Bank.shared) = B.common s ∧
        ∀ j k, z e ∘ B.ref j k = B.letter (((r.coding hu).code (a j)).eval k) := by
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
    exact (out (src e).2.1 (congrArg Prod.snd he) (src e).1 e.2.1).symm


theorem realize (x : r.R × M.Y) (a : (M.E → r.J → r.A) × M.S)
    (va : (r.next hu).game.valid x a) :
    ∃ v, (B.bank p x).circuit.Accept none v ∧
      ∀ e : Edge r, (r.next hu).game.left e = x →
        v ∘ B.out p e = B.letter ((r.next hu).game.proj e a) := by
  have localRow (e : M.E) (he : M.game.right e = x.2) :
      ∃ z, (B.net e x.1).Accept B.yes z ∧ z ∘ B.sym = B.common a.2 ∧
        ∀ j k, z ∘ B.ref j k = B.letter (((r.coding hu).code (a.1 e j)).eval k) :=
    B.complete e x.1 (a.1 e) a.2 (va e he)
  choose! z ok co out using localRow
  refine ⟨(B.bank p x).assemble (B.common a.2) z, (B.bank p x).join ok ?_,?_⟩
  · intro e he i j eq
    change i = B.sym j at eq
    subst i
    exact congrFun (co e he) j
  · intro e he
    have hs : M.game.right (src e).2.1 = x.2 := congrArg Prod.snd he
    funext j
    exact ((B.bank p x).lookup _ z (e:=(src e).2.1) hs _).trans
      (congrFun (out _ hs (src e).1 e.2.1) j)

def presentation : (r.next hu).game.Presentation (Tape u I C) J where
  defaultLabel := input_inhabited r hu
  net x := (B.bank p x).circuit
  o := none
  wires := B.out p
  bits := B.letter
  relation x t := by
    constructor
    · rintro ⟨v,hv,h⟩
      obtain ⟨a,ha,eq⟩ := B.legal p hv
      exact ⟨a,ha,fun e he => (eq e he).trans (h e he)⟩
    · rintro ⟨a,ha,h⟩
      obtain ⟨v,hv,eq⟩ := B.realize p x a ha
      exact ⟨v,hv,fun e he => (eq e he).trans (h e he)⟩

theorem bound [Fintype I] [Fintype C] (hu : 16 ≤ u) (hb : 10 ≤ b)
    (hi : Fintype.card I ≤ u^(32*b)) (hc : Fintype.card C ≤ u^(32*b)) :
    Fintype.card (Tape u I C) ≤ (u^(32*b))^2 := by
  unfold Tape Bank.Tape
  rw [Fintype.card_option,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,← pow_mul,pow_two]
  have pos : 0 < u := by omega
  have big : 1 ≤ u^(32*b) := @Nat.pow_pos u (32*b) pos
  have cap : 1 + u^(8*24) + 1 ≤ u^(32*b) := by
    calc
      _ ≤ u^(8*24) * u := by
        have : 0 < u^(8*24) := by positivity
        nlinarith
      _ = u^(8*24+1) := (pow_succ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right pos (by omega)
  calc
    _ ≤ u^(32*b) + u^(8*24) * u^(32*b) + u^(32*b) :=
      Nat.add_le_add (Nat.add_le_add hc (Nat.mul_le_mul_left _ hi)) big
    _ = (1 + u^(8*24) + 1) * u^(32*b) := by rw [add_mul,add_mul,one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ cap

theorem ready [Fintype I] [Fintype C] [Fintype J] (hb : 10 ≤ b)
    (hl : M.game.LocalSizes (u^8) b)
    (hi : Fintype.card I ≤ u^(32*b)) (hc : Fintype.card C ≤ u^(32*b))
    (hj : Fintype.card J ≤ u^(32*b)) (row : Rows r hu I C J) :
    HasNet b (r.next hu) u := by
  exact ⟨{I := Tape u I C, J := J, net := row.presentation (addresses hl).some,
          tape := bound hu hb hi hc, index := hj}⟩

#print axioms ready
end Rows
end
end FlowShop.Game.Projection.Bundle
