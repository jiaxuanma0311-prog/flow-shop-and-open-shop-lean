import T4.Matrix
import T4.Check
import T4.Enumerate

namespace FinalT4

theorem erase_get {A : Type} [DecidableEq A] (l : Tape A) (j : A) :
    ((l.map (fun e => (e.1,e.2.1))).lookup j).getD 0 = (get l j).1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨i,p,t⟩ := a
    by_cases h : j=i
    · subst i; simp [get]
    · have he : (j == i) = false := by simp [h]
      simpa [get,List.lookup_cons,h,he] using ih

variable {C V : Type} [Catalog C] [DecidableEq C] [DecidableEq V] (g : Formula C V)
  (x : V → Bool) (b : Bool)

def clocked (m : Mac C V) (j : Job C V) := get (rows g x b m) j

theorem raw_eq (m : M g) (j : J g) :
    raw g m j = (clocked g x b m.val j.val).1 := by
  rw [raw,← erase_rows g x b]
  exact erase_get _ _

theorem row_exact (h : Fits g x b) (m : M g) :
    Exact (rows g x b m.val) (jLive g) (clocked g x b m.val) := by
  refine ⟨?_,fun j _ => get_pos _ j⟩
  intro j p t he
  exact ⟨(forward g x b m.val m.property _ he).1,
    get_mem (rows_ok g x b h m.val).1 he⟩

theorem col_exact (h : Fits g x b) (j : J g) :
    Exact (cols g x b j.val) (mLive g) (fun m => clocked g x b m j.val) := by
  constructor
  · intro m p t he
    obtain ⟨hm,hm'⟩ := backward g x b j.val j.property _ he
    exact ⟨hm,get_mem (rows_ok g x b h m).1 hm'⟩
  · intro m hm hp
    exact (forward g x b m hm _ (get_pos _ _ hp)).2

omit [Catalog C] [DecidableEq C] [DecidableEq V] in
theorem all_eight : Fits g x true := fun _ => Or.inl rfl

theorem valid_raw [Catalog V] : Valid (raw g) := by
  let a : V → Bool := fun _ => false
  have h := all_eight g a
  have eq : raw g = fun m j => (clocked g a true m.val j.val).1 :=
    funext fun m => funext (raw_eq g a true m)
  rw [eq]
  constructor
  · intro m j
    by_cases hp : 0 < (clocked g a true m.val j.val).1
    · exact ((rows_ok g a true h m.val).2.1 _ (get_pos _ _ hp)).2.1
    · change (clocked g a true m.val j.val).1 ≤ 4; omega
  · intro m
    exact line_good (rows_ok g a true h m.val) (row_exact g a true h m)
  · intro j
    exact line_good (cols_ok g a true h j.val) (col_exact g a true h j)

theorem schedule_raw (h : Fits g x b) :
    Schedule (raw g) (horizon b) (fun m j => (clocked g x b m.val j.val).2) := by
  have eq : raw g = fun m j => (clocked g x b m.val j.val).1 :=
    funext fun m => funext (raw_eq g x b m)
  rw [eq]
  constructor
  · intro m j hp
    exact ((rows_ok g x b h m.val).2.1 _ (get_pos _ _ hp)).2.2
  · intro m j k ne hp hq
    exact (rows_ok g x b h m.val).sep (get_pos _ _ hp) (get_pos _ _ hq)
      (fun he => ne (Subtype.ext he))
  · intro j m n ne hp hq
    exact (cols_ok g x b h j.val).sep ((col_exact g x b h j).2 _ m.property hp)
      ((col_exact g x b h j).2 _ n.property hq) (fun he => ne (Subtype.ext he))

end FinalT4
