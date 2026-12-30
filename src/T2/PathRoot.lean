import T2.PathReference
import T2.PathMoment
namespace FinalT2.Path.Reference
open FlowShop.CurrentPaths FlowShop.CurrentPaths.Joint FlowShop.CurrentPaths.Joint.Family Finset Real
noncomputable section
variable {T P : ℕ}

def experiment (P s : ℕ) (A : Finset (ℕ × ℕ)) (c : Parameters) (k : Key P) :
    Reader T := fun n t =>
  (draw (Fin (2^depth P))).bind fun u =>
    match choose (depth P) k.val (initialJ s) 0 u.val with
    | none => Law.pt ⟨t,(n:ℝ)+1,[]⟩
    | some v => read A P c v.depth 0 v n t

theorem experiment_valid (P s : ℕ) (A : Finset (ℕ × ℕ)) (c : Parameters) (k : Key P) :
    Valid (T:=T) A (experiment P s A c k) := by
  intro n t
  let F := fun (u : Fin (2^depth P)) =>
    match choose (depth P) k.val (initialJ s) 0 u.val with
    | none => Law.pt (⟨t,(n:ℝ)+1,[]⟩ : Story T)
    | some v => read A P c v.depth 0 v n t
  have aux (u : Fin (2^depth P)) :
      Trace.ValidLaw (Greedy.step A) t (F u) ∧ ∀ i, ((F u).read i).gross = n+1 := by
    let check (p : Law (Story T)) := Trace.ValidLaw (Greedy.step A) t p ∧
      ∀ i, (p.read i).gross = n+1
    change check (F u)
    unfold F
    split
    · constructor
      · intro i
        refine ⟨le_rfl,?_,?_,?_⟩
        · simp [Trace.size,Law.pt]; positivity
        · simp [Law.pt]
        · simp [Law.pt,Trace.count,Trace.cover]; intro j; split <;> first | rfl | omega
      · intro i; rfl
    · rename_i v _
      exact read_valid (T:=T) A P c v.depth 0 v n t
  exact ⟨fun i => (aux i.1).1 i.2,fun i => (aux i.1).2 i.2⟩

def reads (u : Story T) : ℝ := (u.book.filter fun x => decide (x.b.val < T+1)).length
def success (p : Reader T) (n : ℕ) := (p n 0).E (fun u => Kernel.bit (T+1) u.out)
def mass (p : Reader T) (n : ℕ) := (p n 0).E reads
def loss (p : Reader T) (n : ℕ) := (p n 0).E Trace.lost
def zeta (s : ℕ) (p : Reader T) := (1/S s)*∑' n, geomAtom (1/S s) n*mass p n

theorem counted {u : Story T} {A : Finset (ℕ × ℕ)} {t : Clock T}
    (h : Trace.Valid (Greedy.step A) t u) :
    0 ≤ reads u ∧ reads u ≤ u.gross ∧ 0 ≤ u.lost ∧ u.lost ≤ u.gross ∧
    u.gross * Kernel.bit (T+1) u.out ≤ reads u + u.lost := by
  have nn : 0 ≤ u.size := by unfold Trace.size; positivity
  have lo : 0 ≤ reads u := by unfold reads; positivity
  have hi : reads u ≤ u.size := by
    unfold reads Trace.size
    exact_mod_cast List.length_filter_le _ _
  have nl : 0 ≤ u.lost := sub_nonneg.mpr h.bounded
  refine ⟨lo,hi.trans h.bounded,nl,sub_le_self _ nn,?_⟩
  unfold Kernel.bit
  split
  · rename_i fin
    have ok : reads u = u.size := by
      unfold reads Trace.size
      rw [List.filter_eq_self.mpr]
      exact fun e he => decide_eq_true (lt_of_le_of_lt (h.tick e he).2.2 fin)
    rw [ok,Trace.lost]
    linarith
  · rw [mul_zero]; exact add_nonneg lo nl

theorem bounds {A : Finset (ℕ × ℕ)} {p : Reader T} (vp : Valid A p) (n : ℕ) :
    0 ≤ success p n ∧ success p n ≤ 1 ∧
    0 ≤ loss p n ∧ loss p n ≤ n+1 ∧ 0 ≤ mass p n ∧ mass p n ≤ n+1 ∧
    (n+1:ℝ)*success p n ≤ mass p n + loss p n := by
  have h := vp n 0
  let q := p n 0
  have b := fun i => counted (h.1 i)
  have pos := Kernel.indicator (q.map Trace.out) (T+1)
  refine ⟨pos.1,pos.2,?_,?_,?_,?_,?_⟩
  · exact (q.constE 0).symm.le.trans (q.mono fun i => (b i).2.2.1)
  · exact (q.mono (g:=fun _ => (n:ℝ)+1) (f:=Trace.lost)
      (fun i => (b i).2.2.2.1.trans_eq (h.2 i))).trans_eq (q.constE _)
  · exact (q.constE 0).symm.le.trans (q.mono fun i => (b i).1)
  · exact (q.mono (g:=fun _ => (n:ℝ)+1) (f:=reads)
      (fun i => (b i).2.1.trans_eq (h.2 i))).trans_eq (q.constE _)
  · unfold success mass loss
    rw [← Law.scale,← Law.plus]
    apply Law.mono
    intro i
    simpa only [h.2 i] using (b i).2.2.2.2

theorem conditional_mass (hp : 2 ≤ P) (port : PortMap) (a : Fin (P+1)) (ha : 1 ≤ a.val)
    (A : Finset (ℕ × ℕ)) (rangeT : ∀ z ∈ A, 0 < z.2 ∧ z.2 ≤ 4^a.val*P)
    (k : Good A (path P hp port a) (splitSeed P)) (c : Parameters) :
    let s := 4^a.val
    let p : Reader (s*P) := experiment P s A c k.val
    (∀ i, i+1 ≤ s/2 → rawPass P hp port a A k.val ≤ success p i) →
    (∑' i, geomAtom (1/S s) i*loss p i) ≤ S s/80 →
      1/2 ≤ ∑' i, geomAtom (1/S s) i * success p i ∧ 1/50 ≤ zeta s p ∧ zeta s p ≤ 1 := by
  intro s p dom small
  have h4 : 4 ≤ s := (by decide : 4 ≤ 4^1).trans (Nat.pow_le_pow_right (by decide) ha)
  have two : 2 ∣ s := dvd_trans (by decide : 2 ∣ 4) (dvd_pow_self _ (by omega))
  obtain ⟨pos,le,fit⟩ := parameter s h4 two
  have h := bounds (p:=p) (experiment_valid P s A c k.val)
  have good := conditional_success hp port a ha A rangeT k pos le fit (success p)
    (fun i => (h i).1) (fun i => (h i).2.1) dom
  refine ⟨good, finite_read_mass pos le (success p) (loss p) (mass p)
    (fun i => (h i).1) (fun i => (h i).2.1)
    (fun i => (h i).2.2.1) (fun i => (h i).2.2.2.1)
    (fun i => (h i).2.2.2.2.1) (fun i => (h i).2.2.2.2.2.1)
    (fun i => (h i).2.2.2.2.2.2) good ?_⟩
  simpa only [one_div,inv_inv] using small

#print axioms experiment_valid
#print axioms conditional_mass
end
end FinalT2.Path.Reference

