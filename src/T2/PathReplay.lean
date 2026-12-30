import T2.PathScan

namespace FinalT2.Path.Replay
open Finset FlowShop.CurrentPaths.Seed FlowShop.CurrentPaths.Seed.Existence
open FlowShop.CurrentPaths.Joint

variable {P k T : ℕ} {hp : 2 ≤ P}

def todo (k : ℕ) (le : k ≤ segments P hp) : List (Index P hp) :=
  List.ofFn (fun i : Fin k => ⟨segments P hp-k+i.val,by omega⟩)

theorem todo_succ (le : k+1 ≤ segments P hp) :
    todo _ le = (Fin.rev ⟨k,le⟩)::todo k (by omega : k ≤ segments P hp) := by
  unfold todo
  rw [List.ofFn_succ]
  congr 1
  congr 1; funext i;apply Fin.ext;simp only [Fin.val_succ];omega

def push (d : Fixed P hp) (row : ℕ → Letter P) (H : History) (i : Index P hp) : History :=
  let z := record d H.now i (row i.rev.val)
  ⟨z.1.now,H.events++z.1.rev.reverse,z.2⟩

def tail (d : Fixed P hp) (row : ℕ → Letter P) (p : Cursor) (l : List (Index P hp)) :=
  let H := l.foldl (push d row) ⟨p.1,[],0⟩
  runs d.len H.finalPort p.1 p.2 H.events

theorem fold_update (d : Fixed P hp) (row : ℕ → Letter P)
    (H : History) (l : List (Index P hp)) (xs : List Change) :
    l.foldl (push d row) {H with events := xs++H.events} =
    let q := l.foldl (push d row) H
    {q with events := xs++q.events} := by
  induction l generalizing H with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    convert ih (push d row H i) using 2
    simp only [push,List.append_assoc]

theorem fold_forget (d : Fixed P hp) (row : ℕ → Letter P)
    (x : Node) (q : ℕ) (l : List (Index P hp)) (h : l ≠ []) :
    l.foldl (push d row) ⟨x,[],q⟩ = l.foldl (push d row) ⟨x,[],0⟩ := by
  cases l with
  | nil => contradiction
  | cons => rfl

theorem tail_cons (d : Fixed P hp) (row : ℕ → Letter P)
    (m : Memory P hp d.root) (i : Index P hp) (l : List (Index P hp))
    (go : ¬d.root.stop) (e : Endpoint (g P) d.root (sample d m).1)
    (last : i.val+1 ≠ segments P hp) (non : l ≠ []) :
    let a := row i.rev.val
    tail d row (sample d m) (i::l) =
      emit d m i a ++ tail d row (sample d (move d m i a)) l := by
  intro a
  let p := sample d m
  let r := record d p.1 i a
  let ys := r.1.rev.reverse
  have eq : (shift p ys).1 = r.1.now := shifted p.2 (valid d go e i a)
  have old := fold_update d row ⟨r.1.now,[],r.2⟩ l ys
  change l.foldl (push d row) ⟨r.1.now,ys++[],r.2⟩ = _ at old
  rw [List.append_nil,fold_forget d row _ _ _ non] at old
  rw [moved d m i a e]
  simp only [tail,emit,if_neg last,List.foldl_cons,push,List.nil_append]
  change runs d.len (l.foldl (push d row) ⟨r.1.now,ys,r.2⟩).finalPort p.1 p.2
      (l.foldl (push d row) ⟨r.1.now,ys,r.2⟩).events = closed p ys ++
    runs d.len (l.foldl (push d row) ⟨(shift p ys).1,[],0⟩).finalPort
      (shift p ys).1 (shift p ys).2 (l.foldl (push d row) ⟨(shift p ys).1,[],0⟩).events
  rw [old]
  simp only
  rw [runs_cat _ _ p,eq]

theorem tail_single (d : Fixed P hp) (row : ℕ → Letter P)
    (m : Memory P hp d.root) (i : Index P hp)
    (last : i.val+1 = segments P hp) :
    tail d row (sample d m) [i] = emit d m i (row i.rev.val) := by
  simp only [tail,emit,if_pos last,List.foldl_cons,push,List.nil_append,List.foldl_nil]


noncomputable section

theorem replay_todo (d : Fixed P hp) (go : ¬d.root.stop)
    (A : Finset (ℕ × ℕ)) (row : ℕ → Letter P) (u t : Clock T)
    (m : Memory P hp d.root) (e : Endpoint (g P) d.root (sample d m).1)
    (pos : 0 < k) (le : k ≤ segments P hp) :
    onRow (exactProgram (scan d A u)) row k (m,t) =
      if Greedy.run A ((tail d row (sample d m) (todo k le)).flatMap d.children) t < u
      then 1 else 0 := by
  induction k generalizing m t with
  | zero => omega
  | succ k ih =>
    let i : Index P hp := Fin.rev ⟨k,le⟩
    have idx : i.rev.val = k := by simp [i]
    rw [onRow,todo_succ le]
    change onRow (exactProgram (scan d A u)) row k
      ((scan d A u).control k m (row k),(scan d A u).clock k m (row k) t) = _
    have lt : k < segments P hp := le
    simp only [scan,dif_pos lt]
    by_cases z : k = 0
    · have zero (p : Program (Letter P) (Memory P hp d.root × Clock T)) (x) :
          onRow p row k x = if p.accept x then 1 else 0 := by rw [z,onRow]
      have empty : todo k (by omega : k ≤ segments P hp) = [] := by simp [todo,z]
      have last : i.val+1 = segments P hp := by simp only [i,Fin.val_rev];omega
      rw [empty,tail_single d row m i last,idx,zero]
      simp only [exactProgram,decide_eq_true_eq,i]
    · have ne : i.val+1 ≠ segments P hp := by simp only [i,Fin.val_rev];omega
      have non : todo k (by omega : k ≤ segments P hp) ≠ [] := by
        intro eq
        have l := congrArg List.length eq
        simp only [todo,List.length_ofFn,List.length_nil] at l
        contradiction
      have at_next : Endpoint (g P) d.root (sample d (move d m i (row k))).1 := by
        rw [moved d m i _ e,shifted (sample d m).2 (valid d go e i (row k))]
        exact (valid d go e i (row k)).bounds.2.2
      rw [tail_cons d row m i _ go e ne non,idx,List.flatMap_append,read_append]
      exact ih _ _ at_next (by omega) (by omega)

def replay (d : Fixed P hp) (A : Finset (ℕ × ℕ)) (u t : Clock T) (row : ℕ → Letter P) : ℝ :=
  if Greedy.run A ((tail d row (sample d none) (List.finRange (segments P hp))).flatMap d.children) t < u
  then 1 else 0

theorem exact_replay (d : Fixed P hp) (go : ¬d.root.stop)
    (A : Finset (ℕ × ℕ)) (row : ℕ → Letter P) (u t : Clock T) :
    onRow (exactProgram (scan d A u)) row (segments P hp) (none,t) = replay d A u t row := by
  have r := replay_todo d go A row u t none (first_is_endpoint _ _ _) (Rounding.seg_pos hp) le_rfl
  have finish : todo (segments P hp) (by rfl : segments P hp ≤ segments P hp) =
      List.finRange (segments P hp) := by simp [todo,List.finRange]
  rw [finish] at r
  exact r

theorem one_column (d : Fixed P hp) (go : ¬ d.root.stop)
    (A : Finset (ℕ × ℕ)) (u t : Clock T) (large : 3000 ≤ g P) :
    let e := Rounding.eps P
    let a := (1+Rounding.gamma P hp)^(segments P hp + 1)
    let p := mean (fun r : Index P hp → Letter P => replay d A u t (extend r))
    let q := mean (fun i => replay d A u t (extend (constructed P hp i)))
    q+e ≤ a*(p+e) + e ∧ 1-p+e ≤ a*(1-q+e+e) := by
  have b := Rounding.column_error hp large (small hp d.root) (scan d A u) none t
  simp only [←uniform_row, exact_replay d go] at b
  exact b

#print axioms one_column
end
end FinalT2.Path.Replay

