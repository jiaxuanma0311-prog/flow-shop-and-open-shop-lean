import GapGameWorkCodesCost
import GapGameWorkBuildFinal
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build.Expense
open RankCost
set_option maxHeartbeats 900000
variable {S : Type} {m w : ℕ}

/-- Direct lookup when a symbol already has its integer identifier.
    Charge two bounds tests and two array reads. -/
def probe (t : Array (Array Bool)) (i j : ℕ) : Bool :=
  ((t[i]?).bind fun row => row[j]?).getD false

theorem probe_ok (i : Fin m) (j : Fin w) :
    probe (fill m w).1 i.val j.val = Raw.Indexed.word w i.val j := by
  simp [probe,fill,List.getElem?_eq_getElem,i.isLt,j.isLt,(emit_ok _ _).1]

/-- A symbol given as a label instead of an identifier can be looked
    up by an ordinary scan. A visited position costs at most four
    operations (test, comparison, advance, increment). -/
def locate [DecidableEq S] (x : S) : List S → ℕ × ℕ
  | [] => (0,1)
  | s::l =>
    if x = s then (0,2)
    else
      let r := locate x l
      (r.1+1,r.2+4)

theorem locate_ok [DecidableEq S] (x : S) (l : List S) :
    (locate x l).1 = l.idxOf x ∧ (locate x l).2 ≤ 4*l.length + 1 := by
  induction l with
  | nil => simp [locate]
  | cons y l ih =>
    by_cases h : x = y
    · subst y
      simp [locate]
      omega
    simp [locate,h,Ne.symm h,List.idxOf_cons,ih.1]
    omega

def fetch [DecidableEq S] (s : Index S) (t : Array (Array Bool)) (x : S) (j : ℕ) :
    Bool × ℕ :=
  let z := locate x s.items
  (probe t z.1 j,z.2+4)

theorem fetch_ok [Fintype S] [DecidableEq S] (s : Index S) (x : S) (j : Fin w) :
    let z := fetch s (fill (Fintype.card S) w).1 x j.val
    z.1 = Raw.Indexed.word w (number s x).val j ∧ z.2 ≤ 4*Fintype.card S + 5 := by
  have h := locate_ok x s.items
  refine ⟨?_,?_⟩
  · change probe _ (locate x s.items).1 _ = _
    rw [h.1]
    exact probe_ok (number s x) j
  change (locate x s.items).2+4 ≤ _
  rw [s.size] at h
  omega

theorem endpoint {n A : ℕ} [Fintype S] [Nonempty S] (s : Index S)
    (size : Fintype.card S ≤ n^A) (ord : S ≃ Fin (Fintype.card S))
    (j : Fin (degree n A+1)) :
    probe (fill (Fintype.card S) (degree n A+1)).1 (Fintype.card S-1) j.val =
      limit s (Raw.Indexed.code n A size ord) j := by
  let f := Raw.Indexed.code n A size ord
  let cap := Raw.Indexed.last n A S
  have good : Raw.Codes f cap := Raw.Indexed.valid size ord
  have alt := limit_valid s f ⟨_,good⟩
  have eq {x y : Raw.Binary n A} (cx : Raw.Codes f x) (cy : Raw.Codes f y) :
      toLex x ≤ toLex y := by
    rw [← Raw.le_iff,←cy,cx,Raw.le_iff]
  have identity := toLex.injective (le_antisymm (eq alt good) (eq good alt))
  rw [show limit s (Raw.Indexed.code n A size ord) = cap from identity]
  let i : Fin (Fintype.card S) := ⟨_,Nat.sub_lt Fintype.card_pos (by decide : 0 < 1)⟩
  exact probe_ok i j

#print axioms fetch_ok
#print axioms endpoint
end FlowShop.Game.Projection.Bundle.Apply.Work.Build.Expense
