import GapGameWorkCharge

namespace FlowShop.Game.Projection.Bundle.Apply.Work
namespace Index
variable {X Y : Type}

def sum (x : Index X) (y : Index Y) : Index (X ⊕ Y) where
  items := x.items.map Sum.inl ++ y.items.map Sum.inr
  covers p := by
    cases p <;> simp [x.covers,y.covers]
  distinct := by
    apply List.nodup_append.mpr
    refine ⟨x.distinct.map Sum.inl_injective, y.distinct.map Sum.inr_injective,?_⟩
    intro z h j
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simp at j

def opt (x : Index X) : Index (Option X) where
  items := none :: x.items.map some
  covers p := by cases p <;> simp [x.covers]
  distinct := List.nodup_cons.mpr ⟨by simp,x.distinct.map (Option.some_injective X)⟩

def bool : Index Bool := ⟨[false,true],by decide,by intro b;cases b <;> decide⟩
def one : Index Unit := ⟨[()],by decide,by intro b;cases b;decide⟩

def layout (l d : ℕ) (j : Index X) (k : Index Y) :
    Index (Chip.Layout l X Y d) :=
  ((fin l).opt.sum (k.sum (j.prod ((fin (d+1)).prod bool)))).opt

variable {M : Bundle} {u a h : ℕ} {r : M.Input u a h}
def cells (j : Index r.J) (i : Index X) : Index (Check.Cell r X) :=
  let F := field r.q
  (i.sum ((j.prod (F.prod ((fin (r.d+2)).prod F))).sum
    (j.prod (F.prod ((fin (r.d+1)).prod (F.prod F)))))).opt

def tape (j : Index r.J) (i : Index X) (s : Index Y) :
    Index (Rows.Tape u (Check.Cell r X) Y) :=
  (s.sum ((fin ((u^8)^24)).prod (cells (r:=r) j i))).opt

end Index

structure State (M : Bundle) (u a : ℕ) where
  P : Tight M u a
  order : Order M
  I : Index P.I
  J : Index P.J
  cover : Covered M

open SharpFlow.Advice Classical

noncomputable def initial (F : Eliminate.Formula) (x v : Bits) (k : ℕ) (top a : ℕ)
    (ht : 2 ≤ top) (ha : 225 ≤ a) (len : (F.input x v k).length ≤ top) :
    State (base (Eliminate.predicate F x v k)) top a := by
  have size := (Eliminate.QueryGates.bit_count F x v k).trans len
  have lim : top ≤ top^(9*a) := Nat.le_self_pow (by omega) _
  have big : 2 ≤ top^9 := ht.trans (Nat.le_self_pow (by decide) _)
  refine { P := { I := Eliminate.QueryGates.Index F k, J := Unit
                  net := Eliminate.QueryGates.presentation F x v k
                  tape := size.trans lim, index := ?_, degree := ?_, symbols := ?_, pins := ?_ }
           order := ⟨Index.fin (k+1),Index.one,Index.fin (k+1)⟩
           I := (Index.fin (k+1)).sum (Index.bool.sum (Index.fin F.eqs.length))
           J := Index.one, cover := first F x v k }
  · rw [Fintype.card_unit]; exact Nat.pow_pos (by omega)
  · intro y
    refine le_trans (Fintype.card_le_of_injective Subtype.val Subtype.val_injective) ?_
    change Fintype.card (Fin (k+1)) ≤ _
    refine le_trans ?_ (size.trans lim)
    simp only [Eliminate.QueryGates.Index,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
    omega
  · change Fintype.card Bool ≤ _
    rwa [Fintype.card_bool]
  · rw [Fintype.card_unit]; omega

end FlowShop.Game.Projection.Bundle.Apply.Work

