import RunFlowComplete
namespace FlowShop.Cubic
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows FlowShop.RunFlow
noncomputable section
open scoped Classical
set_option maxHeartbeats 900000
variable {s : Shop} {ω M : ℝ}

abbrev Index (s : Shop) := ℕ × Fin s.m × (build s).Label
abbrev Pos (s : Shop) := Index s × Fin s.n × ℕ
abbrev Visit (s : Shop) := Op s × Fin s.m

def tag (L : ℕ) (t : Op s → ℕ) (u : Visit s) : Index s :=
  ((build s).expn u.1, u.2, (build s).rows L (key t) u.2 u.1)

def index {L : ℕ} (r : (build s).Row L) : Index s := (r.1.val,r.2)

def pos {L : ℕ} (r : (build s).Row L) (j : (build s).Col L) : Pos s :=
  (index r,j.1,j.2.val)

theorem unique_slot {L : ℕ} {r r' : (build s).Row L} {j j' : (build s).Col L}
    (h : pos r j = pos r' j') : r = r' ∧ j = j' := by
  rcases j with ⟨a,x⟩
  rcases j' with ⟨b,y⟩
  simp only [pos,index,Prod.mk.injEq] at h
  obtain ⟨⟨e,q⟩,rfl,g⟩ := h
  exact ⟨Prod.ext (Fin.ext e) q,congrArg (Sigma.mk a) (Fin.ext g)⟩

/-- One mark per operation and machine. Even zero coefficients mark
    their rows so that the compact matrix has exactly the old shape. -/
def marked (L : ℕ) (t : Op s → ℕ) :=
  (univ.filter (fun u : Visit s => (build s).expn u.1 < L)).image (tag L t)

theorem mark_live (L : ℕ) (t : Op s → ℕ) (r : (build s).Row L) :
    index r ∈ marked L t ↔ r ∈ live L t := by
  rw [marked,mem_image,live,mem_filter]
  constructor
  · rintro ⟨⟨u,x⟩,_,e⟩
    simp only [tag,index,Prod.mk.injEq] at e
    exact ⟨mem_univ _,u,e.1,by rw [←e.2]⟩
  · rintro ⟨_,u,e,g⟩
    refine ⟨(u,r.2.1),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · exact e.trans_lt r.1.isLt
    · simp [tag,index,e,g]

def dest (L : ℕ) (t : Op s → ℕ) (u : Visit s) : Pos s :=
  (tag L t u,u.1.1,block ((build s).e u.1.1) L u.1.2.val)

theorem in_range (L : ℕ) (t : Op s → ℕ) (u : Visit s) (h : (build s).expn u.1 < L) :
    ∃ r : ↥(live L t), dest L t u = pos r.val ((build s).group L u.1) := by
  let r : (build s).Row L := (⟨_,h⟩,u.2,(build s).rows L (key t) u.2 u.1)
  have m : r ∈ live L t := mem_filter.mpr ⟨mem_univ _,u.1,rfl,rfl⟩
  exact ⟨⟨r,m⟩,rfl⟩

def coefficient (u : Visit s) := (build s).c u.1.1 u.2 u.1.2.val

def value (L : ℕ) (u : Visit s) :=
  coefficient u * FlowShop.Multiscale.wt (L - (build s).expn u.1)

def active (L : ℕ) (u : Visit s) := (build s).expn u.1 < L ∧ coefficient u ≠ 0

end
end FlowShop.Cubic

