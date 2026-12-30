import T4.Chain
import T4.Rows
import T4.Enumerate
import T4.Check

/-! Lemma 8 on the actual variable subgraph. Only the rows indexed by
mChunk are used, so the feasibility assertion here needs no satisfying
assignment. The flag true in rows allows arbitrary assignments on the
rest of the graph. All operations of this subgraph finish by six. -/

namespace FinalT4

variable {C V : Type} [Catalog C] [DecidableEq C] [DecidableEq V]
  (g : Formula C V) (v : V)

def leafSet (a : Bool) : Finset (Job C V) :=
  (Finset.range (2*k g v)).image (.port v a)

theorem leafSet_card (a : Bool) : (leafSet g v a).card = 2*k g v := by
  rw [leafSet,Finset.card_image_of_injective _ (by intro i j h; cases h; rfl)]
  exact Finset.card_range _

theorem leafSet_mem (a : Bool) (i : Nat) :
    Job.port v a i ∈ leafSet g v a ↔ i < 2*k g v := by
  simp [leafSet]

theorem leafSet_disjoint : Disjoint (leafSet g v true) (leafSet g v false) := by
  rw [Finset.disjoint_left]
  intro j h₁ h₂
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h₁
  simp [leafSet] at h₂

omit [DecidableEq C] in
theorem variable_size :
    (mChunk (C:=C) v (k g v)).length + (jChunk (C:=C) v (k g v)).length = 40*k g v + 3 := by
  rw [mChunk_length,jChunk_length]
  omega

omit [DecidableEq C] in
theorem variable_linear (h : Used g) :
    (mChunk (C:=C) v (k g v)).length + (jChunk (C:=C) v (k g v)).length ≤ 43*k g v := by
  rw [variable_size]
  have := k_pos h v
  omega

omit [DecidableEq C] in
private theorem chunk_live {m : Mac C V} (hm : m ∈ mChunk v (k g v)) : mLive g m := by
  cases m <;> simp [mChunk,mLive] at hm ⊢
  · obtain ⟨a,rfl⟩ := hm; omega
  all_goals rcases hm with ⟨a,rfl,_⟩ | ⟨a,rfl,_⟩ <;> assumption

def VarSix (x : V → Bool) : Prop :=
  (∀ m ∈ mChunk v (k g v), OK 6 (rows g x true m)) ∧
  ∀ m ∈ mChunk v (k g v), ∀ n ∈ mChunk v (k g v), m ≠ n →
    ∀ j p t q u, (j,p,t) ∈ rows g x true m → (j,q,u) ∈ rows g x true n → Apart t p u q

theorem variable_six (x : V → Bool) : VarSix g v x := by
  constructor
  · intro m hm
    cases m with
    | main w r =>
      cases hx : x w <;> simp [rows,OK,leg,hx,Apart,posEnd,negEnd] <;> split_ifs <;> simp
    | flip w a r =>
      cases hz : phase (x w) a <;> simp [rows,OK,leg,free,two,hz,Apart] <;> omega
    | fan w a i =>
      cases hz : phase (x w) a <;> simp [rows,OK,leg,free,hz,Apart]
    | tail w a i =>
      cases hz : phase (x w) a <;> simp [rows,OK,leg,free,hz,Apart]
    | _ => simp [mChunk] at hm
  · intro m hm n hn ne j p t q u a b
    have c := cols_ok g x true (fun _ => Or.inl rfl) j
    exact c.sep (forward g x true m (chunk_live g v hm) _ a).2
      (forward g x true n (chunk_live g v hn) _ b).2 ne


def Reserved (x : V → Bool) (a : Bool) (i : Nat) : Prop :=
  let z := phase (x v) a
  let j := Job.port (C:=C) v a i
  j ∈ jChunk v (k g v) ∧
  src g v a i ∈ mChunk v (k g v) ∧ Mac.fan (C:=C) v a i ∈ mChunk v (k g v) ∧
  (j,3,leg z) ∈ rows g x true (src g v a i) ∧
  (j,1,free z + 1) ∈ rows g x true (.fan v a i) ∧
  early (leg z) = z ∧ free z + 2 + 1 ≤ 6 ∧
  ∀ m ∈ mChunk v (k g v), ∀ p t, (j,p,t) ∈ rows g x true m →
    Apart t p (free z) 1 ∧ Apart t p (free z + 2) 1

private theorem chunk_incident (x : V → Bool) (a : Bool) {i : Nat} (hi : i < 2*k g v)
    {m : Mac C V} (hm : m ∈ mChunk v (k g v)) {p t : Nat}
    (ht : (.port v a i,p,t) ∈ rows g x true m) :
    (p = 3 ∧ t = leg (phase (x v) a)) ∨ (p = 1 ∧ t = free (phase (x v) a) + 1) := by
  have u := (forward g x true m (chunk_live g v hm) _ ht).2
  change (m,p,t) ∈ stem g x v a i ++ extras g x (.port v a i) at u
  rcases List.mem_append.mp u with u|u
  · simp [stem,hi] at u
    exact u.imp (fun h => h.2) (fun h => h.2)
  · by_cases hs : supplied g (.port v a i)
    · obtain ⟨⟨o,d⟩,he⟩ := hs
      change supply g o d = _ at he
      rw [← he,extras_eq] at u
      cases d <;> simp [extra] at u <;>
        rcases u with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [mChunk] at hm
    · simp [extras,hs] at u

theorem variable_reserved (x : V → Bool) (a : Bool) {i : Nat} (hi : i < 2*k g v) :
    Reserved g v x a i := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · cases a <;> simp [jChunk] <;> omega
  · cases i <;> cases a <;> simp [src,mChunk] <;> omega
  · cases a <;> simp [mChunk,hi]
  · cases i with
    | zero => cases a <;> simp [rows,src,phase,posEnd,negEnd]
    | succ i => simp [rows,src]
  · simp [rows]
  · cases phase (x v) a <;> rfl
  · cases phase (x v) a <;> decide
  · intro m hm p t ht
    rcases chunk_incident g v x a hi hm ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      cases phase (x v) a <;> simp [leg,free,Apart]



omit [DecidableEq C] in
private theorem own_chunk {m : Mac C V} (hl : mLive g m) (ho : Owns v m) :
    m ∈ mChunk v (k g v) := by
  cases m <;> simp [Owns] at ho <;> subst_vars
  · simp [mLive] at hl; simp [mChunk,hl,Nat.lt_succ_iff]
  all_goals rename_i a _; cases a <;> simp [mLive] at hl <;> simp [mChunk,hl]

def variableTime (x : V → Bool) (m : Mac C V) (j : Job C V) :=
  (get (rows g x true m) j).2

private theorem variable_entry (x : V → Bool) {m : Mac C V} {j : Job C V} {p : Nat}
    (e : Edge g m j p) (ho : Owns v m) :
    (j,p,variableTime g x m j) ∈ rows g x true m := by
  have he := e.2
  rw [← erase_rows g x true m] at he
  obtain ⟨⟨u,q,t⟩,h,h'⟩ := List.mem_map.mp he
  cases h'
  have nd := ((variable_six g v x).1 _ (own_chunk g v e.1 ho)).1
  simpa [variableTime,get_mem nd h] using h

theorem variable_schedule (x : V → Bool) : ChainTimes g (variableTime g x) v 6 := by
  have h := variable_six g v x
  constructor
  · intro m j p e ho
    exact ((h.1 m (own_chunk g v e.1 ho)).2.1 _ (variable_entry g v x e ho)).2.2
  · intro m j l p q e f ne ho
    exact (h.1 m (own_chunk g v e.1 ho)).sep (variable_entry g v x e ho)
      (variable_entry g v x f ho) ne
  · intro m n j p q e f ne hm hn
    exact h.2 m (own_chunk g v e.1 hm) n (own_chunk g v f.1 hn) ne _ _ _ _ _
      (variable_entry g v x e hm) (variable_entry g v x f hn)

theorem variable_value (x : V → Bool) :
    chainValue (variableTime g x) v = x v := by
  simp [chainValue,variableTime,get,rows,posEnd]
  cases x v <;> rfl

/-- The two sets, their size, forced types in seven, and arbitrary
choices in six with both endpoint slots free for subsequent attachment. -/
theorem lemma8 :
    (leafSet g v true).card = 2*k g v ∧
    (leafSet g v false).card = 2*k g v ∧
    Disjoint (leafSet g v true) (leafSet g v false) ∧
    (mChunk (C:=C) v (k g v)).length + (jChunk (C:=C) v (k g v)).length = 40*k g v + 3 ∧
    (∀ s, ChainTimes g s v 7 → ∀ a i, Job.port v a i ∈ leafSet g v a →
      Leaf (s (src g v a i) (.port v a i)) ∧
      early (s (src g v a i) (.port v a i)) = phase (chainValue s v) a) ∧
    (∀ x, ChainTimes g (variableTime g x) v 6 ∧ chainValue (variableTime g x) v = x v ∧
      VarSix g v x ∧
      ∀ a i, Job.port v a i ∈ leafSet g v a → Reserved g v x a i) :=
  ⟨leafSet_card g v true,leafSet_card g v false,leafSet_disjoint g v,variable_size g v,
   fun _ h a i hi => chain_port v h a ((leafSet_mem g v a i).mp hi).le,
   fun x => ⟨variable_schedule g v x,variable_value g v x,variable_six g v x,
     fun a i hi => variable_reserved g v x a ((leafSet_mem g v a i).mp hi)⟩⟩

end FinalT4


