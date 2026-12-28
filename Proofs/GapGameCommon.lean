import GapGameReadout

namespace FlowShop.Game.Projection
open scoped BigOperators
open Classical
noncomputable section

variable {E X Y L S K I J : Type}
variable (G : Projection E X Y L S)

namespace LocalWires
variable {G} {n d : ℕ} [Field K] (B : G.LocalWires K I J) (p : G.Ports d)

/-- Fill all unused ports by zero, including absent incident edges. -/
def look {U V : Type} [Zero V] (f : E → U) (v : E → V) (u : U) : V :=
  if h : ∃ e, f e = u then v h.choose else 0

theorem look_on {U V : Type} [Zero V] (f : E → U) (v : E → V)
    (hf : Function.Injective f) (e : E) : look f v (f e) = v e := by
  have h : ∃ a, f a = f e := ⟨e,rfl⟩
  rw [look, dif_pos h, hf h.choose_spec]

variable (a : X → L) (b : Y → S)

def neighbours (y : Y) (q : Fin d) : I → K :=
  look (fun e => (G.right e,p.r e))
    (fun e => B.encode (G.left e) (a (G.left e))) (y,q)

def register (x : Fin n → X) : Tape n d I → K
  | none => 1
  | some (k,none,i) => B.encode (x k) (a (x k)) i
  | some (k,some (l,q),i) =>
    look (fun e => (G.left e,p.l e))
      (fun e => B.neighbours p a (G.right e) q i) (x k,l)

def message (y : Fin n → Y) : Readout n d I J → K
  | none => 1
  | some (k,.inl j) => B.bits (b (y k)) j
  | some (k,.inr (q,i)) => B.neighbours p a (y k) q i

theorem consistent (ha : ∀ x, G.valid x (a x)) (hb : ∀ e, G.proj e (a (G.left e)) = b (G.right e))
    (e : Fin n → E) :
    B.register p a ((G.parallel n).left e) ∘ B.index p e =
      B.message p a b ((G.parallel n).right e) := by
  ext r
  rcases r with _|⟨k,j|⟨q,i⟩⟩
  · rfl
  · have h := B.agrees (e k) _ (ha (G.left (e k)))
    rw [hb] at h
    exact congrFun h j
  · simp only [Function.comp_apply,index,message]
    split
    · rename_i eq
      subst q
      change B.encode _ _ i = B.neighbours p a (G.right (e k)) (p.r (e k)) i
      rw [neighbours,look_on _ _ (fun u v h => p.runiq u v
        (congrArg Prod.fst h) (congrArg Prod.snd h)) (e k)]
      rfl
    · simp only [register,parallel]
      exact look_on (fun u => (G.left u,p.l u)) _
        (fun u v h => p.luniq u v (congrArg Prod.fst h) (congrArg Prod.snd h)) (e k)

/-- The vector is fixed per left vertex and offset. The readout determining the
    offset is fixed per right vertex, simultaneously for every incident edge. -/
def Coherent (G : Projection E X Y L S) (K : Type) [Field K]
    (o : I) (C : X → Circuit I) (idx : E → J → I) :=
  ∀ [Fintype I] [LinearOrder I] [Fintype J],
    ∃ (vec : X → K → (Slot o → K)) (msg : Y → J → K),
    ∀ (e : E) (u : Seed K J) (xi : K),
      xi + lin (msg (G.right e)) u = 0 →
      orthogonal (vec (G.left e) xi) (W o (C (G.left e)) (idx e) u)

theorem coherent_of_assignment (o : I) (C : X → Circuit I) (idx : E → J → I)
    (reg : X → I → K) (msg : Y → J → K)
    (hv : ∀ x, Valid (C x) o (reg x))
    (hc : ∀ e, reg (G.left e) ∘ idx e = msg (G.right e)) :
    Coherent G K o C idx := by
  intro _ _ _
  refine ⟨fun x xi => pack o (reg x) xi, msg, ?_⟩
  intro e u xi hxi
  exact complete o _ _ _ (hv _) xi (by rwa [hc])

theorem coherent (n : ℕ) (h : G.Perfect) :
    Coherent (G.parallel n) K none (B.circuit d) (B.index p) := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact coherent_of_assignment none (B.circuit d) (B.index p)
    (B.register p a) (B.message p a b)
    (fun x => B.all_valid rfl (fun k => B.lawful _ _ (ha _)))
    (B.consistent p a b ha hb)

theorem dimensions [Fintype I] [Fintype J] (n d : ℕ) :
    Fintype.card (Tape n d I) = 1 + n * ((1 + d^2) * Fintype.card I) ∧
    Fintype.card (Readout n d I J) = 1 + n * (Fintype.card J + d * Fintype.card I) := by
  simp only [Tape,Readout,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum]
  constructor <;> ring

variable {P w z : ℕ} [Fact P.Prime] [Fintype E] [Nonempty E]
    [Fintype X] [Fintype Y] [Fintype S] [Nonempty S]

def PassBound (P : ℕ) [Fact P.Prime] (G : Projection E X Y L S) (o : I)
    (C : X → Circuit I) (idx : E → J → I) :=
  ∀ [Fintype I] [LinearOrder I] [Fintype J] [DecidableEq J]
    (mu : Fin P → X → (Slot o → ZMod P) → ℝ)
    (_ : ∀ i x q, 0 ≤ mu i x q) (_ : ∀ i x, ∑ q, mu i x q ≤ 1),
    ∃ y u, ∀ i, (∑ e, G.inc y e * ∑ q, mu i (G.left e) q *
      ind (orthogonal q (W o (C (G.left e)) (idx e) u))) ≤ 3 / (P:ℝ)

theorem test_of_sound (enc : G.Encoding (ZMod P) I J) (h : G.Sound (1 / (P:ℝ)^2)) :
    PassBound P G enc.o enc.C enc.idx := by
  intro _ _ _ _ mu hn hm
  exact G.lemma4_uniform enc h mu hn hm

/-- Use the actual repeated-game wiring, hence no repeated encoding premise. -/
theorem repeated_test (V : G.LocalWires (ZMod P) I J)
    (legal : ∀ x, ∃ l, G.valid x l) (hw : P ≤ w ^ z)
    (ds : (G.parallel (4*z)).Sound ((4 / (2*(w:ℝ))^2) ^ z)) :
    PassBound P (G.parallel (4*z)) none (V.circuit d) (V.index p) :=
  test_of_sound (V.joint p _ legal)
    (G.repeated_sound (Fact.out : Nat.Prime P).pos hw ds)

#print axioms coherent
#print axioms repeated_test
end LocalWires

end
end FlowShop.Game.Projection
