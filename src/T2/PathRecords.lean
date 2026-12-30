import T2.PathBlock
namespace FinalT2.Path
set_option exponentiation.threshold 1000
variable {α β : Type}

def merge [DecidableEq α] (a : α) (w : ℚ) : LawQ α → LawQ α
  | [] => [(a,w)]
  | (x,u)::xs => if x = a then (x,u+w)::xs else (x,u)::merge a w xs

def pool [DecidableEq α] : LawQ α → LawQ α
  | [] => []
  | (a,w)::xs => merge a w (pool xs)

def E (d : LawQ α) (f : α → ℚ) := (d.map fun x => x.2*f x.1).sum

theorem E_merge [DecidableEq α] (a : α) (w : ℚ) (d : LawQ α) (f : α → ℚ) :
    E (merge a w d) f = w*f a + E d f := by
  induction d with
  | nil => simp [merge,E]
  | cons x l ih =>
    obtain ⟨x,r⟩ := x
    rw [merge]
    split
    · subst x; simp [E];ring
    · simp [E] at ih ⊢;rw [ih];ring

theorem E_pool [DecidableEq α] (d : LawQ α) (f : α → ℚ) : E (pool d) f = E d f := by
  induction d with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨x,r⟩ := x
    rw [pool,E_merge,ih];simp [E]

theorem merge_source [DecidableEq α] {a : α} {w : ℚ} {d : LawQ α} {x : α} {r : ℚ}
    (m : (x,r) ∈ merge a w d) : x = a ∨ ∃ u, (x,u) ∈ d := by
  induction d with
  | nil => simp [merge] at m; exact Or.inl m.1
  | cons z l ih =>
    obtain ⟨z,v⟩ := z
    rw [merge] at m
    split at m
    · subst z
      rcases List.mem_cons.mp m with e|e
      · simp at e; exact Or.inl e.1
      · exact Or.inr ⟨_, List.mem_cons_of_mem _ e⟩
    · rcases List.mem_cons.mp m with e|e
      · exact Or.inr ⟨r,List.mem_cons.mpr (Or.inl e)⟩
      · exact (ih e).imp_right fun ⟨u,hu⟩ => ⟨u,List.mem_cons_of_mem _ hu⟩

theorem pool_source [DecidableEq α] {d : LawQ α} {x : α} {r : ℚ} (m : (x,r) ∈ pool d) :
    ∃ u, (x,u) ∈ d := by
  induction d generalizing r with
  | nil => simp [pool] at m
  | cons z l ih =>
    obtain ⟨z,v⟩ := z
    rw [pool] at m
    rcases merge_source m with rfl|⟨u,hu⟩
    · exact ⟨v, List.mem_cons.mpr (Or.inl rfl)⟩
    · exact ⟨_,List.mem_cons_of_mem _ (ih hu).choose_spec⟩

def bindQ [DecidableEq β] (d : LawQ α) (f : α → LawQ β) : LawQ β :=
  pool (d.flatMap fun x => scale x.2 (f x.1))

theorem bind_source [DecidableEq β] {d : LawQ α} {f : α → LawQ β} {x : β} {r : ℚ}
    (m : (x,r) ∈ bindQ d f) : ∃ a u w, (a,u) ∈ d ∧ (x,w) ∈ f a := by
  obtain ⟨u,hu⟩ := pool_source m
  obtain ⟨⟨a,b⟩,ok,r⟩ := List.mem_flatMap.mp hu
  obtain ⟨⟨z,w⟩,v,e⟩ := List.mem_map.mp r
  simp at e; obtain ⟨rfl,rfl⟩ := e
  exact ⟨a,b,w,ok,v⟩

theorem E_bind [DecidableEq β] (d : LawQ α) (f : α → LawQ β) (g : β → ℚ) :
    E (bindQ d f) g = E d (fun x => E (f x) g) := by
  rw [bindQ,E_pool]
  induction d with
  | nil => rfl
  | cons x l ih =>
    have h (v : LawQ β) : E (scale x.2 v) g = x.2 * E v g := by
      induction v with
      | nil => simp [E,scale]
      | cons z v hi => simp [E,scale] at hi ⊢;rw [hi];ring
    rw [List.flatMap_cons]
    have app (u v : LawQ β) : E (u++v) g = E u g + E v g := by simp [E]
    rw [app,ih,h]
    rfl

/-- Rounded location of a recorded change. -/
structure Cell where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Inhabited, Repr

def cell (P n j : ℕ) : Cell :=
  let c := P^300
  if n-1 ≤ c then ⟨j,j⟩ else
    let i := (j-1)*c/(n-1)
    ⟨(i*(n-1)+c-1)/c+1,((i+1)*(n-1)+c-1)/c⟩

structure Change where
  next : Node
  bin : Cell
  port : ℕ
  deriving DecidableEq, Inhabited, Repr

structure Record where
  now : Node
  rev : List Change
  deriving DecidableEq, Inhabited, Repr

def withPort (P : ℕ) (f : ℕ → α) : LawQ α :=
  (List.range (countRows P)).map fun i => (f i,1/(countRows P:ℚ))

def advance (P n j : ℕ) (v : Node) (r : Record) : LawQ Record :=
  bindQ (transition (g P) v r.now) fun x =>
    if x = r.now then [(r,1)] else
      withPort P fun i => ⟨x,⟨x,cell P n j,i⟩::r.rev⟩

def segment (P n b : ℕ) (v x : Node) : ℕ → LawQ Record
  | 0 => [(⟨x,[]⟩,1)]
  | l+1 => bindQ (segment P n b v x l) (advance P n (b+l+1) v)

/-- The last segment also provides ports for the final, still open run. -/
def segmentLaw (P n b len : ℕ) (v x : Node) (last : Bool) : LawQ (Record × ℕ) :=
  bindQ (segment P n b v x len) fun r =>
    if last then withPort P fun i => (r,i) else [((r,0),1)]

def rounded (m : ℕ) (q : ℚ) := (m*q.num.toNat)/q.den

/-- Assign residual indices to the first outcome in the support. -/
def pick [Inhabited α] (m : ℕ) (d : LawQ α) (r : ℕ) : α :=
  let u := (d.filter (fun x => decide (0 < x.2))).head?.map Prod.fst
  let rec choose : LawQ α → ℕ → α
    | [], _ => u.getD default
    | (x,q)::xs,j => if j < rounded m q then x else choose xs (j-rounded m q)
  choose d r

theorem advance_endpoint {P n j : ℕ} {v : Node} {r s : Record} {a : ℚ}
    (go : ¬v.stop) (e : Endpoint (g P) v r.now) (m : (s,a) ∈ advance P n j v r) :
    Endpoint (g P) v s.now ∧ (s=r ∨ r.now.edge ≤ s.now.base) := by
  obtain ⟨x,u,w,h,k⟩ := bind_source m
  obtain ⟨xh,step,_⟩ := transition_support e go h
  split at k
  · simp at k; obtain ⟨rfl,rfl⟩ := k;exact ⟨e,Or.inl rfl⟩
  · rename_i ne
    obtain ⟨i,_,eq⟩ := List.mem_map.mp k
    simp at eq; obtain ⟨rfl,rfl⟩ := eq
    exact ⟨xh,Or.inr (step.resolve_left ne)⟩

theorem segment_endpoint {P n b l : ℕ} {v x : Node} {r : Record} {a : ℚ} (go : ¬v.stop)
    (e : Endpoint (g P) v x) (m : (r,a) ∈ segment P n b v x l) :
    Endpoint (g P) v r.now := by
  induction l generalizing r a with
  | zero =>
    simp [segment] at m
    obtain ⟨rfl,rfl⟩ := m
    exact e
  | succ l ih =>
    rw [segment] at m
    obtain ⟨r',u,w,h,k⟩ := bind_source m
    exact (advance_endpoint go (ih h) k).1

#print axioms E_bind
#print axioms segment_endpoint
end FinalT2.Path

