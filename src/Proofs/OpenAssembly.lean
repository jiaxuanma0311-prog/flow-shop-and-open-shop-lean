import OpenPadding

/-!
Open shop completeness and the gap, conditional only on incidence
certificates for the weighted graph.  The labels in Layout are fixed
before a truth assignment is chosen.  In particular, a machine and a
job do not get to choose different labels for their common operation.
-/

namespace FlowShop.OpenShop.Global.Assembly

open Padding

variable {V C : Type}

/- A Bool after the variable denotes the reference designation
(true = early).  A second Bool chooses the first or last free slot.
For a main link it records the slot reserved for the incident unit
edge at its selected endpoint. -/
inductive Event (V C : Type) where
  | empty
  | star (v : V) (ref : Bool)
  | main (v : V) (ref first : Bool)
  | middle (v : V) (ref : Bool)
  | side (v : V) (ref first : Bool)
  | path1 (v : V)
  | path2 (v : V)
  | path3 (v : V)
  | readout (c : C) (port : Fin 3)

def duration : Event V C → Nat
  | .empty => 0
  | .star .. => 3
  | .main .. => 2
  | .middle .. | .side .. => 1
  | .path1 .. | .path3 .. | .readout .. => 2
  | .path2 .. => 4

inductive Frame (V C : Type) where
  | empty
  | center (v : V)
  | main (v : V) (ref first : Bool)
  | fan (v : V) (ref : Bool)
  | entry (v : V)
  | path12 (v : V)
  | path23 (v : V)
  | endpoint (c : C) (port : Fin 3)
  | clause (c : C)

def pick {A : Type} (p : Fin 3) (a b c : A) : A :=
  if p = 0 then a else if p = 1 then b else c

def pattern (i j k : C → V) : Frame V C → List (Event V C)
  | .empty => []
  | .center v => [.star v true,.star v false]
  | .main v r u => [.star v r,.main v r u,.side v r u]
  | .fan v r => [.star v r,.side v r true,.middle v r,.side v r false]
  | .entry v => [.star v true,.path1 v]
  | .path12 v => [.path1 v,.path2 v]
  | .path23 v => [.path2 v,.path3 v]
  | .endpoint c p => [.path3 (pick p (i c) (j c) (k c)),.readout c p]
  | .clause c => [.readout c 0,.readout c 1,.readout c 2]

/- The incidence list may omit unused ports.  This covers unselected
ends of main links and terminal leaves without extra cases. -/
structure Layout (P : Matrix) (i j k : C → V) where
  label : Edge → Event V C
  frame : Vertex → Frame V C
  weight : ∀ e, 0 < P e → P e = duration (label e)
  member : ∀ x e, Touch x e → 0 < P e → label e ∈ pattern i j k (frame x)
  distinct : ∀ x e f, Touch x e → Touch x f → 0 < P e → 0 < P f →
    label e = label f → e = f

def deadline (wide : Bool) := if wide then 8 else 6

def signs (i j k : C → V) (wide : Bool) (val : V → Bool) : Prop :=
  if wide then ∀ v, val v = true else
    ∀ c, NAE (val (i c) = true) (val (j c) = true) (val (k c) = true)

def phase (v r : Bool) : Bool := if r then v else !v

def start (i j k : C → V) (wide : Bool) (val : V → Bool) : Event V C → Nat
  | .empty => 0
  | .star v r => edgeStart (phase (val v) r)
  | .main v r u => freeStart (phase (val v) r) + if u then 1 else 0
  | .middle v r => freeStart (phase (val v) r) + 1
  | .side v r u => freeStart (phase (val v) r) + if u then 0 else 2
  | .path1 v => if val v then 4 else 0
  | .path2 v => if val v then 0 else 2
  | .path3 v => if wide then 6 else if val v then 4 else 0
  | .readout c p =>
    if wide then 2 * p.val else
      let z := readSlots (val (i c)) (val (j c)) (val (k c))
      pick p z.1 z.2.1 z.2.2

abbrev Interval := Nat × Nat

def Safe (T : Nat) (l : List Interval) : Prop :=
  (∀ a ∈ l, a.1 + a.2 ≤ T) ∧ l.Pairwise (fun a b => Apart a.1 a.2 b.1 b.2)

def run (i j k : C → V) (wide : Bool) (val : V → Bool) (f : Frame V C) : List Interval :=
  (pattern i j k f).map fun a => (start i j k wide val a,duration a)

theorem end_six {p x} (a : AtSix p x) : Safe 6 [((if p then 4 else 0),2),(x,2)] := by
  cases p <;> simp [AtSix,Six,Safe,Apart] at a ⊢ <;> omega

theorem read_finish {p x} (a : AtSix p x) : x + 2 ≤ 6 := by
  cases p <;> simp [AtSix,Six] at a <;> omega

theorem clause_six {p q r x y z} (a : AtSix p x) (b : AtSix q y) (c : AtSix r z)
    (d : Clause x y z) : Safe 6 [(x,2),(y,2),(z,2)] := by
  have hx := read_finish a
  have hy := read_finish b
  have hz := read_finish c
  simp [Safe,List.pairwise_cons,hx,hy,hz,d.1,d.2.1,d.2.2]

theorem port_cases (p : Fin 3) : p = 0 ∨ p = 1 ∨ p = 2 := by omega

theorem safe_endpoint {i j k : C → V} {w val} (h : signs i j k w val) (c : C) (p : Fin 3) :
    Safe (deadline w) (run i j k w val (.endpoint c p)) := by
  cases w with
  | false =>
    simp only [signs,Bool.false_eq_true,↓reduceIte] at h
    have hs := six_slots _ _ _ (h c)
    rcases port_cases p with rfl | rfl | rfl
    · simpa [deadline,run,pattern,pick,start,duration] using end_six hs.1
    · simpa [deadline,run,pattern,pick,start,duration] using end_six hs.2.1
    · simpa [deadline,run,pattern,pick,start,duration] using end_six hs.2.2.1
  | true =>
    rcases port_cases p with rfl | rfl | rfl <;>
      simp [deadline,run,pattern,pick,start,duration,Safe,Apart] <;> decide

theorem safe_clause {i j k : C → V} {w val} (h : signs i j k w val) (c : C) :
    Safe (deadline w) (run i j k w val (.clause c)) := by
  cases w with
  | false =>
    simp only [signs,Bool.false_eq_true,↓reduceIte] at h
    have hs := six_slots _ _ _ (h c)
    simpa [deadline,run,pattern,pick,start,duration] using
      clause_six hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  | true =>
    simp [deadline,run,pattern,pick,start,duration,Safe,Apart,List.pairwise_cons] <;> decide

theorem safe_frame {i j k : C → V} {w val} (h : signs i j k w val) (f : Frame V C) :
    Safe (deadline w) (run i j k w val f) := by
  cases f with
  | empty => simp [run,pattern,Safe]
  | center v | entry v | path12 v | path23 v =>
    cases w <;> cases a : val v <;>
      simp [deadline,run,pattern,start,duration,phase,a,Safe,Apart,edgeStart]
  | main v r u =>
    cases w <;> cases u <;> cases a : phase (val v) r <;>
      simp [deadline,run,pattern,start,duration,a,Safe,Apart,edgeStart,freeStart,List.pairwise_cons]
  | fan v r =>
    cases w <;> cases a : phase (val v) r <;>
      simp [deadline,run,pattern,start,duration,a,Safe,Apart,edgeStart,freeStart,List.pairwise_cons]
  | endpoint c p => exact safe_endpoint h c p
  | clause c => exact safe_clause h c

theorem distinct_mem {A : Type} {R : A → A → Prop} (symm : ∀ x y, R x y → R y x)
    {l : List A} (pairs : l.Pairwise R) {x y : A} (a : x ∈ l) (b : y ∈ l)
    (ne : x ≠ y) : R x y := by
  induction l with
  | nil => simp at a
  | cons e l ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp pairs
    rcases List.mem_cons.mp a with rfl | hx
    · exact head y ((List.mem_cons.mp b).resolve_left (Ne.symm ne))
    · rcases List.mem_cons.mp b with rfl | hy
      · exact symm _ _ (head _ hx)
      · exact ih tail hx hy

theorem common {e f : Edge} (m : Meet e f) : ∃ x, Touch x e ∧ Touch x f := by
  rcases m.2 with a | a
  · exact ⟨(false,e.1),Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,a⟩⟩
  · exact ⟨(true,e.2),Or.inr ⟨rfl,rfl⟩,Or.inr ⟨rfl,a⟩⟩

theorem assemble {P : Matrix} {i j k : C → V} (g : Layout P i j k) {w val}
    (h : signs i j k w val) :
    Base P (deadline w) (fun e => start i j k w val (g.label e)) := by
  constructor
  · intro e he
    have hx : Touch (false,e.1) e := Or.inl ⟨rfl,rfl⟩
    have t := safe_frame h (g.frame (false,e.1))
    rw [g.weight e he]
    exact t.1 _ (List.mem_map_of_mem (g.member _ e hx he))
  · intro e f meet he hf
    obtain ⟨x,xe,xf⟩ := common meet
    have ne : g.label e ≠ g.label f := fun eq =>
      meet.1 (g.distinct x e f xe xf he hf eq)
    have pairs := List.pairwise_map.mp (safe_frame h (g.frame x)).2
    rw [g.weight e he,g.weight f hf]
    exact distinct_mem (fun _ _ t => Or.symm t) pairs
      (g.member x e xe he) (g.member x f xf hf) ne

theorem six_schedule {P : Matrix} {i j k : C → V} (g : Layout P i j k)
    (a : Sat i j k) : ∃ s, Base P 6 s := by
  classical
  obtain ⟨val,h⟩ := a
  have z : signs i j k false (fun v => decide (val v)) := by
    simp [signs]
    exact h
  exact ⟨_,assemble g z⟩

theorem eight_schedule {P : Matrix} {i j k : C → V} (g : Layout P i j k) :
    ∃ s, Base P 8 s := by
  have z : signs i j k true (fun _ => true) := by simp [signs]
  exact ⟨_,assemble g z⟩

theorem base_monotone {P T T' s} (h : Base P T s) (a : T ≤ T') : Base P T' s :=
  ⟨fun e he => Nat.le_trans (h.fin e he) a,h.sep⟩

theorem contains_star {P : Matrix} {i j k : C → V} (g : Contains P i j k) (c : C) :
    ∃ e f, StarAt P e f := by
  obtain ⟨_,clauses⟩ := g
  obtain ⟨_,_,_,first,_⟩ := clauses c
  obtain ⟨_,_,_,_,_,occ,_⟩ := first
  obtain ⟨_,_,_,_,_,_,star,_⟩ := occ
  exact ⟨_,_,star⟩

theorem at_least_six {P : Matrix} {i j k : C → V} {T s} (g : Contains P i j k)
    (c : C) (h : Base P T s) : 6 ≤ T := by
  obtain ⟨e,f,a,b,m⟩ := contains_star g c
  have he : 0 < P e := by omega
  have hf : 0 < P f := by omega
  have de := h.fin e he
  have df := h.fin f hf
  have u := h.sep e f m he hf
  rw [a] at de u
  rw [b] at df u
  exact star_lower u de df

theorem short_sat {P : Matrix} {i j k : C → V} {T s} (g : Contains P i j k)
    (h : Base P T s) (lt : T < 8) : Sat i j k := by
  have b := base_monotone h (show T ≤ 7 by omega)
  have seven : Seven P s := ⟨b.fin,b.sep⟩
  exact extract_assignment (seven.project g)

theorem base_gap {P : Matrix} {i j k : C → V} (g : Layout P i j k)
    (u : Contains P i j k) (c : C) (T : Nat) :
    (∃ s, Base P T s) ↔ 6 ≤ T ∧ (Sat i j k ∨ 8 ≤ T) := by
  constructor
  · rintro ⟨s,h⟩
    refine ⟨at_least_six u c h,?_⟩
    by_cases d : 8 ≤ T
    · exact Or.inr d
    · exact Or.inl (short_sat u h (by omega))
  · rintro ⟨a,sat | b⟩
    · obtain ⟨s,h⟩ := six_schedule g sat
      exact ⟨s,base_monotone h a⟩
    · obtain ⟨s,h⟩ := eight_schedule g
      exact ⟨s,base_monotone h b⟩

theorem padded_gap {P : Matrix} {i j k : C → V} (g : Layout P i j k)
    (u : Contains P i j k) (c : C) (es : Vertex → List Edge)
    (covers : ∀ v e, Touch v e → 0 < P e → e ∈ es v) (T : Nat) :
    (∃ S, Padded P (fun v => ((es v).map P).sum) T S) ↔ 6 ≤ T ∧ (Sat i j k ∨ 8 ≤ T) := by
  constructor
  · rintro ⟨S,h⟩
    exact (base_gap g u c T).mp ⟨_,restrict_schedule h⟩
  · intro h
    exact (feasible_iff h.1 es covers).mpr ((base_gap g u c T).mpr h)

end FlowShop.OpenShop.Global.Assembly
