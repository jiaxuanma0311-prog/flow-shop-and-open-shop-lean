import SearchPolyCNFFees
import SearchPolyCNFMass

namespace SharpFlow.Advice.Eliminate.SearchPoly.CNF

open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
open Uniform Registers Sampling.Flexible
set_option maxHeartbeats 700000
set_option maxRecDepth 3500

variable {D : Class} (M : Machine D)
theorem packed :
    Can M formula (fun xs => W.pair (cm (a xs)) (.pair (cm (b xs)) (cm (c xs)))) :=
  ⟨_, columns_computable M.toNative, pack_at⟩

theorem size_rows (xs : List Clause) : (cm (a xs)).list.length = rows xs := by
  simp only [cm,codeArray,list_seq,List.length_ofFn,rows]

theorem row_can : Can M formula (fun xs => W.nat (rows xs)) := by
  apply ((packed M).left.comp (M.len M.identity)).congr
  intro xs
  rw [size_rows]

theorem row_bound : Bound M formula rows :=
  ⟨_,(packed M).left,fun xs => (size_rows xs).symm.le⟩

theorem width_can : Can M formula (fun xs => W.nat (vars xs)) :=
  (Can.const M formula (.nat 3)).mul (row_can M)

theorem width_bound : Bound M formula vars :=
  (Bound.const M formula 3).mul (row_bound M)

theorem fee_can : Can M formula (fun xs => W.nat (fees xs)) := by
  have packedWord : Can M formula (fun xs => packP.eval (formula xs)) :=
    ⟨_,columns_computable M.toNative,fun _ => rfl⟩
  exact (((Can.const M formula .nil).pair packedWord).comp (M.toNative.program feeP)).congr
    (fun xs => fee_at xs)

theorem preparation : Can M formula (fun xs => W.nat (Wiring.preparation xs)) := by
  have n : Can M formula (fun xs => W.nat (List.length xs)) := by
    apply ((Can.input M formula).comp (M.len M.identity)).congr
    simp [formula]
  apply (((((Can.const M formula (.nat 5)).mul n).add
    (Can.const M formula (.nat 2))).add (width_can M)).add (fee_can M)).congr
  intro xs
  rw [prep_eq]

theorem cap_bound : Bound M formula capacity := by
  have k := Bound.const M formula
  have n := row_bound M
  have ylim := (k 11).mul n
  have r : Bound M formula R := ((width_bound M).add ylim).add (k 12)
  have z := ylim.add (k 4)
  have block : Bound M formula (fun xs => Work.block (11*rows xs)) :=
    ((k 20).mul z).add (z.mul z)
  have fees := (k 1).add (n.mul ((k 16).add ((k 3).mul block)))
  exact ((((ylim.mul (((k 2).mul r).add (k 2))).add r).add (k 2)).add fees).add (k 3)

abbrev keyAt (i : Step rows) := offset i.x i.k i.lt
abbrev ctx := Step.ctx (n:=rows) formula state

theorem pick : Can M ctx (fun i => W.nat (keyAt i).val) :=
  ((row_can M).weaken rows state).sub ((Can.index M formula rows state).add (Can.const M ctx (.nat 1)))

theorem lookup (col : ∀ xs : List Clause, Cl (countRows xs) → Literal (vars xs))
    (h : Can M formula (fun xs => cm (col xs))) :
    Can M ctx (fun i => W.pair (.nat (col i.x (keyAt i)).1.val) (.bit (col i.x (keyAt i)).2)) := by
  apply (((h.weaken rows state).pair (pick M)).comp
    (M.key (M.left M.identity) (M.right M.identity) (M.const .nil))).congr
  intro i
  exact read_array (codePair idx W.bit) (col i.x) (keyAt i) .nil

universe u
variable {M} {X : Type u} {w : X → W} {x y : X → ℕ}

theorem join_fee (h : Can M w (fun s => W.nat (x s))) (k : Can M w (fun s => W.nat (y s))) :
    Can M w (fun s => W.nat (Work.joinVisits (x s) (y s))) := by
  have num (n : ℕ) := Can.const M w (.nat n)
  have t := k.add (num 1)
  exact (t.add (t.mul (num 3))).add ((h.add (num 1)).mul (t.add (num 2)))

theorem neg_fee (h : Can M w (fun s => W.nat (x s))) :
    Can M w (fun s => W.nat (Work.negVisits (x s))) :=
  (h.add (Can.const M w (.nat 1))).mul (Can.const M w (.nat 3))

theorem or_fee (h : Can M w (fun s => W.nat (x s))) (k : Can M w (fun s => W.nat (y s))) :
    Can M w (fun s => W.nat (Work.orVisits (x s) (y s))) := by
  have one := Can.const M w (.nat 1)
  exact ((neg_fee h).add (neg_fee k)).add (join_fee (h.add one) (k.add one))

theorem and_fee (h : Can M w (fun s => W.nat (x s))) (k : Can M w (fun s => W.nat (y s))) :
    Can M w (fun s => W.nat (Work.andVisits (x s) (y s))) :=
  (join_fee h k).add (neg_fee ((h.add k).add (Can.const M w (.nat 1))))

end SharpFlow.Advice.Eliminate.SearchPoly.CNF
