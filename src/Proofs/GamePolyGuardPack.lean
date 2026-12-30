import GamePolyGuardProof
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 8500

open UniformWork Build Slots Incidence Sparse
namespace GuardStep
variable {L : Class} {m : Native L}


open RecodeStep in
def span (r : W) := (base r).num + ((keys r).list.length + 1 +
  ((writes r).list.length + (symbols r).list.length * ((writes r).list.length+1)))

def upper (R : W) (n : ℕ) :=
  Digits.digitRow (.pair (Slots.get R (.nat 0)) (.nat (n-1)))

theorem upper_poly {f g : W → W} (ops : CheckOps m) (h : m.poly f) (j : m.poly g) :
    m.poly (fun x => upper (f x) (g x).num) := by
  have p := m.pair (get_poly h (m.const (.nat 0))) (m.sub j (m.const (.nat 1)))
  have q := m.compose p (Digits.row_poly ops)
  exact q

theorem span_poly {f : W → W} (h : m.poly f) : m.poly (fun x => W.nat (span (f x))) := by
  have w := m.len (m.left (m.right h))
  have y := m.len (m.left (m.right (m.right h)))
  have k := m.len (m.left (m.right (m.right (m.right h))))
  have a := m.const (.nat 1)
  exact m.add (m.left h) (m.add (m.add k a) (m.add w (m.mul y (m.add w a))))

theorem bound_ok {n A : ℕ} {D : Deck n A} {num : D.S ≃ Fin (Fintype.card D.S)}
    (v : Build.Key D num) (V : Work.Index D.S) :
    Build.limit V v.words = Raw.Indexed.last n A D.S := by
  rw [v.canonical]
  have h := Build.limit_valid V (Raw.encoding D num) (Raw.rank D num)
  have e : Raw.Codes (Raw.encoding D num) (Raw.Indexed.last n A D.S) :=
    Raw.Indexed.valid D.alphabet num
  apply toLex.injective
  apply le_antisymm
  · exact (Raw.le_iff _ _).mp ((e _).mp ((h _).mpr ((Raw.le_iff _ _).mpr le_rfl)))
  · exact (Raw.le_iff _ _).mp ((h _).mp ((e _).mpr ((Raw.le_iff _ _).mpr le_rfl)))

theorem upper_ok {n A : ℕ} {D : Deck n A} {num : D.S ≃ Fin (Fintype.card D.S)}
    (v : Build.Key D num) (V : Work.Index D.S) (R : W)
    (h : (Slots.get R (.nat 0)).list.length = Bundle.Apply.degree n A+1) :
    upper R (Fintype.card D.S) = tab (Work.Index.fin _) (fun i => .bit (Build.limit V v.words i)) := by
  simp only [upper,Digits.digitRow,pref,suff,W.num,h,bound_ok,Raw.Indexed.last]
  rw [(RankCost.emit_ok _ _).1,←RankCost.list_form]
  simp only [bits,codeList,List.map_map,Function.comp_def,tab,Work.Index.fin]

variable {l d c : ℕ} {J S K U : Type}
    {input : U ↪ (Fin (d+1) → Bool)}
    {code : S ↪ (Fin (c+1) → Bool)} {g : (J → U) → Option S}
    [DecidableEq S] [DecidableEq K] [Fintype S] [Fintype K]
    (Y : Work.Index S) (V : Work.Index K) (enc : S ↪ (K → Bool))
    (B : Raw.Gate l input code g) (Q : Work.Index J)

omit [DecidableEq S] [DecidableEq K] in
theorem span_ok (G : W) :
    span (RecodeStep.src Y V enc B G) = Fintype.card (Raw.Recode.Tape l c S K) := by
  simp only [span,RecodeStep.src,RecodeStep.config,RecodeStep.keys,RecodeStep.base,
    RecodeStep.writes,RecodeStep.symbols,pref,suff,W.num,ids_length,tab_list,List.length_map,
    Work.Index.size,Raw.Recode.Tape,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,
    Fintype.card_fin]

theorem ins_ok :
    ins Q (Build.convert Y V enc B) = ins Q B := by
  have eq (j : J) (i : Fin (d+1)) :
      W.nat ((Build.convert Y V enc B).read j i).val = .nat (B.read j i).val :=
    RecodeStep.old_ok l c Y V (B.read j i)
  simp only [ins,eq]

omit [Fintype S] [Fintype K] [DecidableEq S] [DecidableEq K] in
theorem width_ok [Nonempty J] : (Slots.get (ins Q B) (.nat 0)).list.length = d+1 := by
  rw [ins,Emit.first_at,tab_list,List.length_map,Work.Index.size,Fintype.card_fin]

#print axioms upper_ok
#print axioms ins_ok

end GuardStep
end SharpFlow.Advice.Eliminate.GamePoly

