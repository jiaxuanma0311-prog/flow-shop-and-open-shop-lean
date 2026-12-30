import T2.LinearMoment
import T2.LinearRows
import GapGameCommon

namespace FinalT2.Linear
open FlowShop.Game Projection Projection.LocalWires
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 4200
variable {K X Y E I J B R S L : Type} {n d P : ℕ} [Fact P.Prime]

theorem lemma4 [Fintype E] [Nonempty E] [Fintype X] [Fintype Y]
    [Fintype I] [Fintype B] [Fintype J] [DecidableEq J] [Fintype S] [Nonempty S]
    (G : Test (ZMod P) X Y E I J B R S)
    (sound : G.game.RobustSound (1 / (P:ℝ)^2))
    (mu : Fin P → X → Data I B (ZMod P) → ℝ)
    (hn : ∀ i x d, 0 ≤ mu i x d) (hm : ∀ i x, ∑ d, mu i x d ≤ 1) :
    ∃ y u, ∀ i, (∑ e, G.game.inc y e * ∑ d, mu i (G.left e) d *
      ind (orthogonal d (G.space e u))) ≤ 3 / (P:ℝ) := by
  have cq : cardR (ZMod P) = P := by simp [cardR,ZMod.card]
  obtain ⟨y,u,h⟩ := G.simultaneous_tests (by rwa [cq]) (by simp [ZMod.card]) mu hn hm
  refine ⟨y,u,fun i => ?_⟩
  have a := h i
  rw [Test.accept,Fintype.sum_prod_type,cq] at a
  simpa only [Test.test,Test.mass,Test.accepted,Finset.mul_sum,mul_assoc] using a

abbrev Blocks (n d : ℕ) (I J : Type) :=
  Option (Fin n × Fin d × (J ⊕ Fin d × I))
abbrev Variables (n d : ℕ) (I J : Type) :=
  Coord (Tape n 0 I) (Blocks n d I J)

variable [Field K] {G : Projection E X Y L S} (V : G.LocalWires K I J) (p : G.Ports d)

/-- Each repetition stores one block for each base left port.
The repeated challenge reads one of these blocks per coordinate. -/
def repeated (n : ℕ) : Test K (Fin n → X) (Fin n → Y) (Fin n → E)
    (Tape n 0 I) (Readout n d I J) (Blocks n d I J) (Fin n × J) (Fin n → S) where
  left := (G.parallel n).left
  right := (G.parallel n).right
  onto := (G.parallel n).onto
  circuit := V.circuit 0
  o := none
  block e
    | none => none
    | some (a,s) => some (a,p.l (e a),s)
  own e
    | none => none
    | some (a,_,i) => some (a,.inr (p.r (e a),i))
  pins e q := own q.1 (V.out (e q.1) q.2)
  proj q := some (q.1,.inl q.2)
  label _ z a := V.read (fun j => z (a,j))

def leftTape (a : X → L) (x : Fin n → X) : Tape n 0 I → K
  | none => 1
  | some (k,_,i) => V.encode (x k) (a (x k)) i

def allCols (a : X → L) (b : Y → S) (x : Fin n → X) : Blocks n d I J → K
  | none => 1
  | some (k,l,s) =>
    look (fun e => (G.left e,p.l e))
      (fun e => match s with
        | .inl j => V.bits (b (G.right e)) j
        | .inr (q,i) => V.neighbours p a (G.right e) q i) (x k,l)

theorem consistent (a : X → L) (b : Y → S) (e : Fin n → E) (j : Readout n d I J) :
    allCols V p a b ((G.parallel n).left e) ((repeated V p n).block e j) =
      V.message p a b ((G.parallel n).right e) j := by
  rcases j with _|⟨k,s⟩
  · rfl
  · simp only [repeated,allCols,parallel]
    rw [look_on _ _ (fun u v h => p.luniq u v (congrArg Prod.fst h) (congrArg Prod.snd h)) (e k)]
    cases s <;> rfl

theorem completeness [Fintype I] [Fintype J] (n : ℕ) (yes : G.Perfect) :
    ∃ (vec : (Fin n → X) → K → Variables n d I J → K)
      (msg : (Fin n → Y) → Readout n d I J → K),
      ∀ (e : Fin n → E) (u : Seed K (Readout n d I J)),
      orthogonal (vec ((G.parallel n).left e) (-lin (msg ((G.parallel n).right e)) u))
        ((repeated V p n).space e u) := by
  obtain ⟨a,b,ha,hb⟩ := yes
  refine ⟨fun x => Test.fill (leftTape V a x) (allCols V p a b x),V.message p a b,?_⟩
  intro e u
  rw [Test.accepted]
  apply (repeated V p n).rank_one (leftTape V a) (allCols V p a b) (V.message p a b)
  · intro x
    exact V.all_valid rfl (fun k => V.lawful _ _ (ha _))
  · exact consistent V p a b
  · rintro f (_|⟨k,t,i⟩)
    · rfl
    · change V.neighbours p a (G.right (f k)) (p.r (f k)) i =
        V.encode (G.left (f k)) (a (G.left (f k))) i
      rw [neighbours,look_on _ _ (fun u v h => p.runiq u v
        (congrArg Prod.fst h) (congrArg Prod.snd h)) (f k)]
  · rintro f ⟨k,j⟩
    have h := V.agrees (f k) _ (ha (G.left (f k)))
    rw [hb] at h
    exact (congrFun h j).symm

theorem robust [Fintype E] [Nonempty E] {v : ℝ} (sound : (G.parallel n).RobustSound v) :
    (repeated V p n).game.RobustSound v := by
  intro a b
  let l (x : Fin n → X) (k : Fin n) := V.decode (x k) (a x ∘ own k)
  refine le_trans (avg_mono ?_) (sound l b)
  intro e
  apply ind_mono
  rintro ⟨ok,h⟩
  have val : Valid (V.circuit 0 ((G.parallel n).left e)) none (a ((G.parallel n).left e)) := ok
  refine ⟨fun k => V.legal _ _ (V.own_valid val k),?_⟩
  exact (funext (fun k => (V.trueOutput (e k) _ (V.own_valid val k)).symm)).trans h

theorem dimensions [Fintype I] [Fintype J] (n d : ℕ) :
    let rows := 1 + n * Fintype.card I
    let width := Fintype.card J + d * Fintype.card I
    Fintype.card (Readout n d I J) = 1 + n*width ∧
    Fintype.card (Variables n d I J) = 2*rows + rows*(1+n*d*width) := by
  simp only [Variables,Coord,Blocks,Tape,Readout,Fintype.card_option,Fintype.card_prod,
    Fintype.card_sum,Fintype.card_fin]
  constructor <;> ring

#print axioms lemma4
#print axioms completeness
#print axioms robust
end
end FinalT2.Linear
