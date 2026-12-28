import GapGameDecode

namespace FlowShop.Game.Projection
open scoped BigOperators
open Classical
noncomputable section

variable {E X Y L S K I J : Type}
variable (G : Projection E X Y L S)

abbrev Incoming (y : Y) := {e : E // G.right e = y}

instance incoming_ne (y : Y) : Nonempty (G.Incoming y) := by
  obtain ⟨e,h⟩ := G.onto y
  exact ⟨e,h⟩

def home (e : E) : G.Incoming (G.right e) := ⟨e,rfl⟩

variable [Fintype E]

theorem incoming_eq (y : Y) (f : E → ℝ) :
    avg (fun z : G.Incoming y => f z.val) = ∑ e, G.inc y e * f e := by
  have p (g : E → ℝ) : (∑ z : G.Incoming y, g z.val) = ∑ e, ind (G.right e = y) * g e := by
    simp only [ind,ite_mul,one_mul,zero_mul]
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter (fun e => G.right e = y))
      (by intro i; simp) g).symm
  have deg : cardR (G.Incoming y) = G.deg y := by
    simpa [cardR,deg] using p (fun _ => 1)
  unfold avg inc
  rw [deg,p]
  simp_rw [div_mul_eq_mul_div, Finset.sum_div]

variable {R : Type} [Field K]
variable (step : ∀ y, G.Incoming y → R → G.Incoming y)
    (code : S → Polynomial K)

/-- Edges are indexed by a target incidence, an evaluation coordinate, and
    a reverse port of the regular graph on incidences. -/
def fromPort (e : E) (r : R) := (step _ (G.home e) r).val

def reduced [Nonempty R] : Projection (R × K × E) X (E × K) L K where
  left u := G.left (G.fromPort step u.2.2 u.1)
  right u := (u.2.2,u.2.1)
  valid := G.valid
  proj u a := (code (G.proj (G.fromPort step u.2.2 u.1) a)).eval u.2.1
  onto y := ⟨(Classical.arbitrary R,y.2,y.1),rfl⟩

omit [Fintype E] in
theorem reduced_perfect [Nonempty R] (h : G.Perfect) : (G.reduced step code).Perfect := by
  obtain ⟨a,b,ha,hb⟩ := h
  refine ⟨a,fun y => (code (b (G.right y.1))).eval y.2,ha,?_⟩
  rintro ⟨r,k,e⟩
  change (code (G.proj (G.fromPort step e r) (a (G.left (G.fromPort step e r))))).eval k = _
  rw [hb]
  have q : G.right (G.fromPort step e r) = G.right e := (step _ (G.home e) r).property
  rw [q]
  rfl

variable [Fintype Y] [Fintype S] [Nonempty S] [Nonempty E]
  [Fintype R] [Nonempty R] [Fintype K]

theorem reduced_sound {v δ : ℝ} {degree : ℕ} (sound : G.RobustSound v)
    (hd : 0 ≤ δ)
    (spectral : ∀ y (f : G.Incoming y → ℝ),
        avg (fun z => avg (fun r => f (step y z r)) ^ 2) ≤
        avg f ^ 2 + δ * avg (fun z => f z ^2))
    (inj : Function.Injective code) (short : ∀ s, (code s).natDegree ≤ degree)
    (a : X → L) (b : E × K → K) :
    (avg (fun e => ind ((G.reduced step code).validHit e
        (a ((G.reduced step code).left e)) (b ((G.reduced step code).right e))))) ^ 2 ≤
      v + δ + (degree:ℝ) / cardR K := by
  have h := G.degree_reduction sound a G.Incoming (fun _ z => z.val)
    G.incoming_eq step hd spectral code inj short (fun _ z k => b (z.val,k))
  let F (y : Y) (z : G.Incoming y) := avg (fun t => avg (fun r =>
    Code.hit code
      (fun z' : G.Incoming y => G.valid (G.left z'.val) (a (G.left z'.val)))
      (fun z' => G.proj z'.val (a (G.left z'.val)))
      (fun k => b (z.val,k)) (step y z r) t))
  change (∑ y, G.prob y * avg (F y)) ^ 2 ≤ _ at h
  rw [← G.right_marginal (fun y => avg (F y))] at h
  have conv (y : Y) : avg (F y) = ∑ e, G.inc y e * F (G.right e) (G.home e) := by
    rw [← G.incoming_eq y (fun e => F (G.right e) (G.home e))]
    apply congrArg avg
    funext z
    obtain ⟨e,rfl⟩ := z
    rfl
  rw [avg_prod,avg_prod]
  have m : avg (fun e => avg (F (G.right e))) = avg (fun e => F (G.right e) (G.home e)) := by
    rw [G.right_marginal (fun y => avg (F y))]
    simp_rw [conv]
    exact G.uniform (fun _ e => F (G.right e) (G.home e))
  rw [m] at h
  exact h

#print axioms reduced_sound

end
end FlowShop.Game.Projection
