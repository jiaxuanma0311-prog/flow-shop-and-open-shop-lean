import GapGameApplyFHY
import RouteMatchingTransport

namespace FlowShop.Game.Projection.Bundle.Apply.Work

/-- In contrast with an arbitrary Fintype, this carries a concrete order.
    Products keep parallel edges distinct and filter preserves this order. -/
structure Index (X : Type) where
  items : List X
  distinct : items.Nodup
  covers : ∀ x : X, x ∈ items

namespace Index
variable {X Y : Type}
def rank [DecidableEq X] (s : Index X) : X ≃ Fin s.items.length where
  toFun x := ⟨_,List.idxOf_lt_length (s.covers x)⟩
  invFun i := s.items.get i
  left_inv _ := List.idxOf_get _
  right_inv i := Fin.ext (List.get_idxOf s.distinct i)

theorem size [Fintype X] (s : Index X) : s.items.length = Fintype.card X := by
  classical
  exact (Fintype.card_fin _).symm.trans (Fintype.card_congr s.rank.symm)

def fin (n : ℕ) : Index (Fin n) :=
  ⟨List.finRange n,List.nodup_finRange _,List.mem_finRange⟩

def prod (a : Index X) (b : Index Y) : Index (X × Y) :=
  ⟨a.items ×ˢ b.items,a.distinct.product b.distinct,fun _ => List.mem_product.mpr ⟨a.covers _,b.covers _⟩⟩

def via (a : Index X) (e : X ≃ Y) : Index Y :=
  ⟨a.items.map e,a.distinct.map e.injective,fun y =>
    List.mem_map.mpr ⟨e.symm y,a.covers _,e.apply_symm_apply y⟩⟩

def field (q : ℕ) [NeZero q] : Index (ZMod q) :=
  (fin q).via (ZMod.finEquiv q).toEquiv

def select (a : Index X) (P : X → Prop) [DecidablePred P] :
    Index {x // P x} where
  items := (a.items.filter (fun x => decide (P x))).attachWith P
    (fun x h => of_decide_eq_true (List.mem_filter.mp h).2)
  distinct := by
    apply List.Nodup.of_map Subtype.val
    have h : ∀ x ∈ a.items.filter (fun x => decide (P x)), P x :=
      fun _ p => of_decide_eq_true (List.mem_filter.mp p).2
    have e := List.attachWith_map_val (f:=id) h
    simp only [List.map_id,id_eq] at e
    rw [e]
    exact a.distinct.filter _
  covers x := (List.mem_attachWith _ _).mpr
    (List.mem_filter.mpr ⟨a.covers _,decide_eq_true x.property⟩)

theorem select_le (a : Index X) (P : X → Prop) [DecidablePred P] :
    (a.select P).items.length ≤ a.items.length := by
  unfold select
  rw [List.length_attachWith]
  exact List.length_filter_le _ _

def fibre (a : Index X) [DecidableEq Y] (f : X → Y) (y : Y) :=
  a.select (fun x => f x = y)

theorem fibre_le (a : Index X) [DecidableEq Y] (f : X → Y) (y : Y) :
    (a.fibre f y).items.length ≤ a.items.length :=
  a.select_le _

def load (a : Index X) (f : X → Y) : Array Y := (a.items.map f).toArray
def read [DecidableEq X] (a : Index X) (t : Array Y) (x : X) : Option Y :=
  t[(a.rank x).val]?

theorem reads [DecidableEq X] (a : Index X) (f : X → Y) (x : X) :
    a.read (a.load f) x = some (f x) := by
  unfold read load rank
  simp only [List.getElem?_toArray,List.getElem?_map,Equiv.coe_fn_mk,
    List.getElem?_idxOf (a.covers x)]
  rfl

theorem sum_bound (s : Index X) (w : X → ℕ) {m : ℕ} (h : ∀ x, w x ≤ m) :
    (s.items.map w).sum ≤ s.items.length * m := by
  simpa using (s.items.map w).sum_le_card_nsmul m (by
    intro n hn
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hn
    exact h x)

end Index
end FlowShop.Game.Projection.Bundle.Apply.Work

