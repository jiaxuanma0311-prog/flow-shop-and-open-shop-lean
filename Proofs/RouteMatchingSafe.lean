import MatrixWorkMain
namespace SharpFlow.Tests.Ports.Numbered.Safe
open MatrixWork SharpFlow.Advice.Eliminate
set_option maxHeartbeats 220000

/-- The default agrees with the existing MatrixWork.replay. A separate
    presence check makes a missing entry different from a stored zero. -/
def get (P N : ℕ) (a : PathTable) (e : ℕ)
    (z : Fin N) (j : Fin (Window.lengthAt P e)) : ℕ :=
  (fetch a e z.val j.val).getD 0

def next {L : ℕ} (v : Fin L → ℕ) (j : Fin L) : Bool :=
  if h : j.val+1 < L then decide (v j < v ⟨j.val+1,h⟩) else true

def check (P N J : ℕ) (a : PathTable) : Bool :=
  decide (0 < J) && (List.finRange P).all fun e =>
    let row := List.finRange (Window.lengthAt P e.val)
    (List.finRange N).all fun z =>
      row.all fun j =>
        (fetch a e.val z.val j.val).isSome &&
          decide (get P N a e.val z j < J) && next (get P N a e.val z) j

variable {P N J L : ℕ} {a : PathTable}

theorem strict (v : Fin L → ℕ) (ok : ∀ j, next v j = true) : StrictMono v := by
  intro i j
  rcases j with ⟨j,hj⟩
  induction j with
  | zero =>
    intro h
    exact False.elim (Nat.not_lt_zero _ h)
  | succ j ih =>
    intro hi
    change i.val < j+1 at hi
    let y : Fin L := ⟨j,by omega⟩
    have hy : y.val+1 < L := hj
    have step := ok y
    rw [next,dif_pos hy,decide_eq_true_iff] at step
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
    · exact lt_trans (ih (by omega) h) step
    · have eq : i = y := Fin.ext h
      rw [eq]
      exact step

structure Admissible (P N J : ℕ) (a : PathTable) : Prop where
  pos : 0 < J
  present : ∀ e, e < P → ∀ (z : Fin N) (j : Fin (Window.lengthAt P e)),
    fetch a e z.val j.val = some (get P N a e z j)
  bounded : ∀ e, e < P → ∀ z j, get P N a e z j < J
  inc : ∀ e, e < P → ∀ z, StrictMono (get P N a e z)

theorem check_iff : check P N J a = true ↔ Admissible P N J a := by
  simp only [check,Bool.and_eq_true,decide_eq_true_iff,List.all_eq_true,
    List.mem_finRange,forall_const]
  constructor
  · rintro ⟨pos,ok⟩
    refine ⟨pos,?_,fun e he z j => (ok ⟨e,he⟩ z j).1.2,
      fun e he z => strict _ (fun j => (ok ⟨e,he⟩ z j).2)⟩
    intro e he z j
    have h : (fetch a e z.val j.val).isSome = true := (ok ⟨e,he⟩ z j).1.1
    unfold get
    cases h' : fetch a e z.val j.val with
    | none => simp [h'] at h
    | some val => rfl
  · intro h
    refine ⟨h.pos,?_⟩
    intro e z j
    refine ⟨⟨?_,h.bounded e e.isLt z j⟩,?_⟩
    · rw [h.present _ e.isLt z j];rfl
    · unfold next
      split
      · exact decide_eq_true (h.inc _ e.isLt z (Nat.lt_succ_self _))
      · rfl

/-- No path-quality certificate or advice-validity test enters this computation. -/
def read (P N J : ℕ) (a : PathTable) : Option (Family P (Fin N)) :=
  if h : check P N J a = true then
    some ⟨J,(check_iff.mp h).pos,get P N a,(check_iff.mp h).bounded,(check_iff.mp h).inc⟩
  else none

theorem sound {f : Family P (Fin N)} (ok : read P N J a = some f) :
    f.size = J ∧ Realizes a f ∧ f.path = get P N a := by
  unfold read at ok
  split at ok
  · rename_i h
    cases ok
    exact ⟨rfl,(check_iff.mp h).present,rfl⟩
  · contradiction

theorem complete {f : Family P (Fin N)} (size : f.size = J) (ok : Realizes a f) :
    read P N J a = some (replay P N J a ⟨f,size,ok⟩) := by
  have h : Admissible P N J a := by
    let g := replay P N J a ⟨f,size,ok⟩
    refine ⟨g.pos,?_,g.bounded,g.inc⟩
    intro e he z j
    simp only [get,ok e he z j,Option.getD_some]
  rw [read,dif_pos (check_iff.mpr h)]
  rfl

theorem none_iff :
    read P N J a = none ↔ ¬ ∃ f : Family P (Fin N), f.size = J ∧ Realizes a f := by
  constructor
  · rintro bad ⟨f,size,ok⟩
    rw [complete size ok] at bad
    contradiction
  · intro bad
    cases h : read P N J a with
    | none => rfl
    | some f => exact False.elim (bad ⟨f,(sound h).1,(sound h).2.1⟩)

theorem transfer {f : Family P (Fin N)} {p d : ℕ} (size : f.size = J)
    (ok : Realizes a f)
    (bound : ∀ e, e < P → Window.PathBound (f.path e) p d J P) :
    ∃ g : Family P (Fin N), read P N J a = some g ∧ g.size = J ∧
      (∀ e, e < P → g.path e = f.path e) ∧
      ∀ e, e < P → Window.PathBound (g.path e) p d g.size P := by
  refine ⟨replay P N J a ⟨f,size,ok⟩,complete size ok,rfl,?_,replay_bound size ok bound⟩
  intro e he
  funext z j
  simp only [replay,ok e he z j,Option.getD_some]

end SharpFlow.Tests.Ports.Numbered.Safe

#print axioms SharpFlow.Tests.Ports.Numbered.Safe.transfer

