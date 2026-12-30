import GamePolyNand
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots
namespace Emit
open Polish
variable {M : Bundle} {T a : ℕ} (s : Build.Source M T a) (x : M.X)

abbrev Terminal := s.state.P.Terminal x (Build.Field M)

/-- The input names identify constant leaves and the three integers
    (original edge, wire, column), with no equality oracle on labels. -/
def name : Terminal s x → W
  | .inl b => .bit b
  | .inr (p,j) => .pair (location s x p) (.nat j.val)

theorem name_injective : Function.Injective (name s x) := by
  letI := s.eqE
  letI := s.eqI
  rintro (b|⟨⟨e,i⟩,j⟩) (c|⟨⟨f,k⟩,l⟩) <;>
    simp [name,location,edgeId,Slots.wire,addr_eq,Subtype.ext_iff,Fin.ext_iff]

def table : Build.Table s.state.P x (Build.Field M) :=
  letI := s.eqX
  (Book.input s).table x

def anchor : Tight.Old M x :=
  letI := s.eqX
  Build.Data.anchor s.state x

theorem first_at {A : Type} [Nonempty A] (i : Work.Index A) (v : A → W) :
    get (tab i v) (.nat 0) = v (Build.first i) := by
  rw [Slots.get,GamePoly.read,tab_list,List.getElem?_map,show (W.nat 0).num = 0 by rfl]
  have h : 0 < i.items.length := by
    obtain ⟨w⟩ := (inferInstance : Nonempty A)
    exact List.length_pos_of_mem (i.covers w)
  rw [List.getElem?_eq_getElem h]
  rfl

theorem anchor_ok :
    get (incident (localState s x)) (.nat 0) = edgeId s (anchor s x).val := by
  letI := s.eqX
  letI := s.state.cover x
  rw [incident_ok]
  exact first_at (Build.Data.incident s.state x) (fun e => edgeId s e.val)

variable {d : W → Terminal s x} (good : Function.LeftInverse d (name s x))

include good
theorem const_ok (b : Bool) : Encodes d (ret (.bit b)) (.ret (.inl b)) :=
  ret_ok (good (.inl b))

theorem check_ok (p : s.state.P.Position x) (u : Alphabet M) :
    Encodes d (checkWord (location s x p) (Book.record s u)) ((table s x).equals p u) := by
  let I := Work.Index.fin (Batch.scaleWidth M+1)
  let v := fun j : Build.Field M => W.bit ((Book.input s).bits u j)
  let f := fun i => Polish.compare (ret (.pair (location s x p) (.nat i))) (ret (get (tab I v) (.nat i)))
  change Encodes d (many true (.bit true) (nums (tab I v).list.length f)) _
  have len : (tab I v).list.length = I.items.length := by rw [tab_list,List.length_map]
  rw [len,nums_tab I f (fun j => f (idx I j)) (fun _ => rfl)]
  refine many_ok true (good (.inl true)) I.items _
    (fun j => NAND.compare (.ret (.inr (p,j))) (.ret (.inl ((Book.input s).bits u j)))) ?_
  intro j
  unfold f
  change Encodes d (Polish.compare (ret (.pair (location s x p) (.nat (idx I j))))
    (ret (get (tab I v) (addr I j)))) _
  rw [get_tab,show idx I j = j.val from idx_fin j]
  exact compare_ok (ret_ok (good (.inr (p,j)))) (const_ok s x good _)

theorem lookup_ok (p : s.state.P.Position x) (j : W) (f : Alphabet M → Bool)
    (hf : ∀ y, digit j (Book.record s y) = .bit (f y)) :
    Encodes d (lookup (localState s x) (location s x p) j) ((table s x).lookup p f) := by
  rw [lookup,Book.book_ok,tab_list,List.map_map]
  refine many_ok false (good (.inl false)) (Book.alphabet s).items _
    (fun y => ((table s x).equals p y).conj (.ret (.inl (f y)))) ?_
  intro y
  simp only [Function.comp_def,hf]
  exact conj_ok (check_ok s x good p y) (const_ok s x good _)

theorem witness_ok (i : s.state.P.I) :
    Encodes d (witness (localState s x) (Slots.wire s i)) ((table s x).witness (anchor s x) i) := by
  rw [witness,anchor_ok]
  exact lookup_ok s x good (anchor s x,i) .nil Prod.snd (fun _ => rfl)

theorem at_pin (p : s.state.P.Position x) (j : s.state.P.J) :
    Encodes d (lookup (localState s x) (location s x p) (pin s j))
      ((table s x).lookup p fun z => s.state.P.net.bits z.1 j) := by
  letI := s.eqJ
  refine lookup_ok s x good _ _ _ ?_
  intro y
  have e : pin s j ≠ .nil := by simp [pin,addr]
  rw [digit,if_neg e]
  exact get_tab s.state.J (fun k => .bit (s.state.P.net.bits y.1 k)) j

theorem output_ok (e : Tight.Old M x) (j : s.state.P.J) :
    Encodes d (outputAt (localState s x) (edgeId s e.val) (pin s j)) ((table s x).output e j) :=
  at_pin s x good (e,s.state.P.net.o) j

theorem copy_ok (p : s.state.P.Position x) :
    Encodes d (copy (localState s x) (location s x p)) ((table s x).copy p) := by
  rw [copy,pins_ok,tab_list,List.map_map]
  refine many_ok true (good (.inl true)) s.state.J.items _
    (fun j => NAND.compare ((table s x).lookup p (fun z => s.state.P.net.bits z.1 j))
      ((table s x).output p.1 j)) ?_
  exact fun j => compare_ok (at_pin s x good p j) (output_ok s x good p.1 j)

theorem clause_ok (p : s.state.P.toCompact.Slots x) :
    Encodes d (clause (localState s x) (address s x p)) ((table s x).clause (anchor s x) p) := by
  have w := witness_ok s x good
  rcases p with (⟨i,j,k⟩|⟨i,j⟩|⟨i,j⟩|i|i|⟨e,j,i⟩)
  · exact compare_ok (w k) (conj_ok (w i) (w j))
  · exact compare_ok (w j) (neg_ok (w i))
  · exact compare_ok (w j) (w i)
  · exact compare_ok (w i) (const_ok s x good true)
  · exact compare_ok (w i) (const_ok s x good false)
  · exact compare_ok (w i) (output_ok s x good e j)

theorem active_ok (p : s.state.P.toCompact.Slots x) :
    Encodes d (active (localState s x) (.pair (.bit ((Book.input s).flags x p)) (address s x p)))
      ((table s x).active (anchor s x) p) := by
  have e : (table s x).flag p = (Book.input s).flags x p := rfl
  simp only [active,W.fst,W.snd,W.ok,Table.active,e]
  split
  · exact clause_ok s x good p
  · exact const_ok s x good true

theorem gates_ok :
    Encodes d (gates (localState s x)) ((table s x).emit (anchor s x)) := by
  letI := s.eqX
  rw [gates,points_ok,flagged_ok s x (Book.input s),tab_list,tab_list,List.map_map,List.map_map]
  exact conj_ok
    (many_ok true (good (.inl true)) (Build.Data.positions s.state x).items _
      (table s x).copy (copy_ok s x good))
    (many_ok true (good (.inl true)) (Build.Data.slots s.state x).items _
      ((table s x).active (anchor s x)) (active_ok s x good))

theorem description_ok (ht : 16 ≤ T) (ha : 225 ≤ a) :
    letI := s.eqX
    (gates (localState s x)).list.foldr (Polish.run d) [] = [((Book.input s).description ht ha x).net] :=
  gates_ok s x good []

omit good
def batch (u : W) := seq (u.fst.snd.fst.list.map (fun i => gates (.pair u i)))

theorem batch_poly (ops : CheckOps m) : m.poly batch :=
  m.map (m.left (m.right (m.left m.identity))) (gates_poly ops)

theorem batch_ok : batch (state s) = tab s.state.order.X (fun y => gates (localState s y)) := by
  letI := s.eqX
  change seq ((ids s.state.order.X.items.length).list.map (fun i => gates (.pair (state s) i))) = _
  rw [ids_addr,tab_list,List.map_map]
  rfl
end Emit

end SharpFlow.Advice.Eliminate.GamePoly
