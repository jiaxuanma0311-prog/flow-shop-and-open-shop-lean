import PathWorkReady
import PathWorkCapacity
import PathWorkPad
namespace PathWork
open FlowShop.CurrentPaths Joint Joint.Family Joint.Forest Joint.Preorder Joint.Preorder.Meter
open Seed Seed.Existence SharpFlow.Advice.Eliminate.Traversal
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open SharpFlow SharpFlow.Advice.Eliminate
noncomputable section
variable {a : Input} {b P : ℕ}

abbrev ID (b P : ℕ) := Fin (2^seedSize b P)

def points (a : Input) (b P e : ℕ) (z : ID b P) : Fin (Window.lengthAt P e) → ℕ :=
  fun i => (finished a b P e z.val).xs[i.val]?.getD 0

theorem of_length {L : ℕ} (xs : List ℕ) (eq : xs.length = L) :
    List.ofFn (fun i : Fin L => xs[i.val]?.getD 0) = xs := by
  subst L
  exact (congrArg List.ofFn (show (fun i : Fin xs.length => xs[i.val]?.getD 0) = xs.get by
    funext i;rw [List.getElem?_eq_getElem i.isLt];rfl)).trans (List.ofFn_get _)

variable (v : Data a b P) (hb : 2 ≤ b) (hp : 2 ≤ P)
    (large : 240*depthFactor (2^b) ≤ P)

include v hb hp large in
theorem complete (e : ℕ) (he : e < P) (z : ID b P) :
    let l := (finished a b P e z.val).xs
    let u := (produce a b P e z.val).xs
    let s := Window.lengthAt P e
    Interval 0 (2^D b P) l ∧ l.length = s ∧
    List.ofFn (points a b P e z) = l ∧
    (u.take s).Sublist l ∧ (s ≤ u.length → l = u.take s) := by
  intro l u s
  let y := (number b P).symm z
  have ok := (bounds (hb:=hb) (hp:=hp) (large:=large) v he).valid y.1 y.2
  change Interval 0 (2^D b P) (produce a b P e (number b P y).val).xs at ok
  rw [show number b P y = z from Equiv.apply_symm_apply _ _] at ok
  obtain ⟨inr,len,sub,eq⟩ := adjusted (space (Nat.sub_le P e) b) ok
  exact ⟨inr,len,of_length l len,sub,eq⟩

def family : Tests.Family P (ID b P) where
  size := 2^D b P
  pos := by positivity
  path := points a b P
  bounded := by
    intro e he z j
    obtain ⟨ok,_,eq,_⟩ := complete v hb hp large e he z
    refine (ok.2 _ ?_).2
    rw [←eq]
    exact List.mem_ofFn.mpr ⟨j,rfl⟩
  inc := by
    intro e he z
    obtain ⟨ok,_,eq,_⟩ := complete v hb hp large e he z
    exact List.pairwise_ofFn.mp (eq.symm ▸ ok.1)

theorem actual {d : ℕ} (hb' : 26 ≤ b) (big : Orders.threshold b ≤ P)
    (fit : Fits 501 100 d) : FamilyData (family v hb hp large) 1 d := by
  let R := concrete v hb hp large
  have ok : Ready hb hp R := ready v
  apply ok.explicit_data hb' large big fit _ (R.split.trans (number b P)) rfl
  intro e he k u len
  let z := number b P (R.split (k,u))
  change (produce a b P e z.val).xs.Sublist (List.ofFn (points a b P e z))
  obtain ⟨_,_,eq,sub,_⟩ := complete v hb hp large e he z
  rw [eq]
  change (produce a b P e z.val).xs.length ≤ Window.lengthAt P e at len
  rwa [List.take_of_length_le len] at sub

theorem lookup (e : ℕ) (he : e < P) (z : ID b P) :
    (enumerate a b P).1[e]?.bind (fun row => row[z.val]?) =
      some (List.ofFn ((family v hb hp large).path e z)) := by
  change _ = some (List.ofFn (points a b P e z))
  rw [entry a b P e z.val he z.isLt,(complete v hb hp large e he z).2.2.1]

theorem printed (e : ℕ) (he : e < P) (z : ID b P) (j : Fin (Window.lengthAt P e)) :
    ((enumerate a b P).1[e]?.bind (fun row => row[z.val]?)).bind (fun l => l[j.val]?) =
      some ((family v hb hp large).path e z j) := by
  rw [lookup v hb hp large e he z]
  simp [List.getElem?_ofFn]

end
end PathWork
