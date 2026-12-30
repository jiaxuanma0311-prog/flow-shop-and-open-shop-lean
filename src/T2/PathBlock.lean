import T2.PathParameters

namespace FinalT2.Path
set_option exponentiation.threshold 1100

/-- A prefix occupies [base, base + 2^depth).  The remaining number of
zero turns is the exponent in its geometric label parameter. -/
structure Node where
  base : ℕ
  depth : ℕ
  zeros : ℕ
  deriving DecidableEq, Inhabited, Repr

def Node.stop (v : Node) := v.depth = 0 ∨ v.zeros = 0
instance (v : Node) : Decidable v.stop := inferInstanceAs (Decidable (v.depth = 0 ∨ v.zeros = 0))
def Node.edge (v : Node) := v.base+2^v.depth
def Node.l (v : Node) : Node := ⟨v.base,v.depth-1,v.zeros-1⟩
def Node.r (v : Node) : Node := ⟨v.base+2^(v.depth-1),v.depth-1,v.zeros⟩
def Node.rate (v : Node) : ℚ := ((2^24:ℚ)/(2^24+1))^v.zeros
def Node.gate (_v : Node) (b : ℕ) := b % (2^25) < 2^24+1
instance (v : Node) (b : ℕ) : Decidable (v.gate b) :=
  inferInstanceAs (Decidable (b % (2^25) < 2^24+1))

def leftMass : ℚ := 1/2+1/2^25

theorem Node.split {v : Node} (go : ¬v.stop) :
    v.l.edge = v.r.base ∧ v.r.edge = v.edge ∧ v.l.base = v.base := by
  have h : 0 < v.depth := Nat.pos_of_ne_zero (fun e => go (Or.inl e))
  refine ⟨rfl,?_,rfl⟩
  simp only [edge,r]
  rw [show 2^v.depth = 2^(v.depth-1)*2 by
    rw [←pow_succ, Nat.sub_add_cancel h]]
  omega

theorem Node.rate_pos (v : Node) : 0 < v.rate := by unfold rate; positivity

theorem Node.rate_le (v : Node) : v.rate ≤ 1 :=
  pow_le_one₀ (by norm_num : (0:ℚ) ≤ 2^24/(2^24+1)) (by norm_num)

theorem Node.rate_lt {v : Node} (go : ¬v.stop) : v.rate < 1 := by
  unfold rate
  exact pow_lt_one₀ (by norm_num) (by norm_num) (fun h => go (Or.inr h))

theorem Node.left_rate {v : Node} (go : ¬v.stop) :
    v.l.rate = (1+2*(1/2^25:ℚ))*v.rate := by
  have h : 0 < v.zeros := Nat.pos_of_ne_zero (fun e => go (Or.inr e))
  simp only [rate,l]
  rw [show ((2^24:ℚ)/(2^24+1))^v.zeros =
    ((2^24:ℚ)/(2^24+1))^(v.zeros-1) * ((2^24:ℚ)/(2^24+1))
    by rw [←pow_succ,Nat.sub_add_cancel h]]
  ring

/-- Initial descent consumes at most 25 bits per edge. -/
def first : ℕ → Node → ℕ → Node
  | 0, v, _ => v
  | h+1, v, u =>
    if v.stop then v else first h (if v.gate u then v.l else v.r) (u/2^25)

abbrev LawQ (α : Type) := List (α × ℚ)

def scale {α : Type} (a : ℚ) (d : LawQ α) : LawQ α := d.map fun x => (x.1,a*x.2)
def total {α : Type} (d : LawQ α) := (d.map Prod.snd).sum

theorem scale_total {α : Type} (a : ℚ) (d : LawQ α) :
    total (scale a d) = a*total d := by
  induction d with
  | nil => simp [total,scale]
  | cons x l ih => simp [total,scale] at ih ⊢; rw [ih,mul_add]

theorem total_append {α : Type} (d e : LawQ α) :
    total (d ++ e) = total d + total e := by simp [total]

def firstLaw : ℕ → Node → LawQ Node
  | 0,v => [(v,1)]
  | h+1,v => if v.stop then [(v,1)] else
      scale leftMass (firstLaw h v.l) ++ scale (1-leftMass) (firstLaw h v.r)

theorem first_total (h : ℕ) (v : Node) : total (firstLaw h v) = 1 := by
  induction h generalizing v with
  | zero => simp [firstLaw,total]
  | succ h ih =>
    rw [firstLaw]
    split
    · simp [total]
    · rw [total_append,scale_total,scale_total,ih,ih]; ring

inductive Endpoint : ℕ → Node → Node → Prop
  | floor (v) : Endpoint 0 v v
  | terminal {v h} : v.stop → Endpoint (h+1) v v
  | left {v h x} : ¬v.stop → Endpoint h v.l x → Endpoint (h+1) v x
  | right {v h x} : ¬v.stop → Endpoint h v.r x → Endpoint (h+1) v x

theorem first_is_endpoint (h : ℕ) (v : Node) (u : ℕ) : Endpoint h v (first h v u) := by
  induction h generalizing v u with
  | zero => exact .floor _
  | succ h ih =>
    rw [first]
    split
    · exact .terminal (by assumption)
    · split
      · exact .left (by assumption) (ih _ _)
      · exact .right (by assumption) (ih _ _)

theorem first_support {h v x a} (m : (x,a) ∈ firstLaw h v) :
    Endpoint h v x ∧ 0 ≤ a := by
  induction h generalizing v x a with
  | zero =>
    simp [firstLaw] at m
    obtain ⟨rfl,rfl⟩ := m
    exact ⟨.floor _,by norm_num⟩
  | succ h ih =>
    rw [firstLaw] at m
    split at m
    · rename_i u
      simp at m; obtain ⟨rfl,rfl⟩ := m
      exact ⟨.terminal u,by norm_num⟩
    · rename_i u
      rcases List.mem_append.mp m with m|m
      · obtain ⟨⟨b,c⟩,e,z⟩ := List.mem_map.mp m
        simp at z; obtain ⟨rfl,rfl⟩ := z
        exact ⟨.left u (ih e).1,mul_nonneg (by norm_num [leftMass]) (ih e).2⟩
      · obtain ⟨⟨b,c⟩,e,z⟩ := List.mem_map.mp m
        simp at z; obtain ⟨rfl,rfl⟩ := z
        exact ⟨.right u (ih e).1,mul_nonneg (by norm_num [leftMass]) (ih e).2⟩

theorem Endpoint.range {h v x} (e : Endpoint h v x) :
    v.base ≤ x.base ∧ x.edge ≤ v.edge ∧ (x.stop ∨ x.depth+h = v.depth) := by
  induction e with
  | floor v => exact ⟨le_rfl,le_rfl,Or.inr rfl⟩
  | terminal u => exact ⟨le_rfl,le_rfl,Or.inl u⟩
  | @left v h x h0 _ ih =>
    have z := v.split h0
    have p : 0 < v.depth := Nat.pos_of_ne_zero (fun a => h0 (Or.inl a))
    have a : v.r.base ≤ v.r.edge := Nat.le_add_right _ _
    refine ⟨ih.1,ih.2.1.trans (z.1.le.trans (a.trans_eq z.2.1)),ih.2.2.imp_right ?_⟩
    simp only [Node.l]; omega
  | @right v h x h0 _ ih =>
    have z := v.split h0
    have p : 0 < v.depth := Nat.pos_of_ne_zero (fun a => h0 (Or.inl a))
    have a : v.base ≤ v.r.base := Nat.le_add_right _ _
    refine ⟨a.trans ih.1, ih.2.1.trans_eq z.2.1,ih.2.2.imp_right ?_⟩
    simp only [Node.r]; omega

/-- Law of changes only, before conditioning on a nonstopping draw.
A left turn contributes its restart interval followed by a fresh descent. -/
def changes : ℕ → Node → Node → LawQ Node
  | 0, _, _ => []
  | h+1,v,x =>
    if v.stop then []
    else if x.base < v.r.base then
      scale (v.l.rate-v.rate) (firstLaw h v.r) ++ changes h v.l x
    else changes h v.r x

theorem changes_total {h v x} (e : Endpoint h v x) :
    total (changes h v x) = x.rate-v.rate := by
  induction e with
  | floor v => simp [changes,total]
  | terminal u => simp [changes,u,total]
  | @left v h x h0 a ih =>
    have m := a.range.2.1
    have b : x.base < x.edge := Nat.lt_add_of_pos_right (by positivity)
    rw [changes,if_neg h0,if_pos (b.trans_le (m.trans_eq (v.split h0).1)),
      total_append,scale_total,first_total,ih]
    ring
  | @right v h x h0 a ih =>
    rw [changes,if_neg h0,if_neg (not_lt_of_ge a.range.1),ih]; rfl

def transition (h : ℕ) (v x : Node) : LawQ Node :=
  scale (1/(1-v.rate)) ((x,1-x.rate) :: changes h v x)

theorem transition_total {h v x} (e : Endpoint h v x) (go : ¬v.stop) :
    total (transition h v x) = 1 := by
  rw [transition,scale_total,show total ((x,1-x.rate) :: changes h v x)
    = 1-x.rate+total (changes h v x) by simp [total],changes_total e]
  have ne : 1-v.rate ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Node.rate_lt go))
  field_simp

theorem changes_support {h v x} (e : Endpoint h v x) {u : Node} {a : ℚ}
    (m : (u,a) ∈ changes h v x) : Endpoint h v u ∧ x.edge ≤ u.base ∧ 0 ≤ a := by
  induction e generalizing u a with
  | floor v => simp [changes] at m
  | terminal st => simp [changes,st] at m
  | @left v h x go e ih =>
    have l := e.range.2.1.trans_eq (v.split go).1
    have k : x.base < x.edge := Nat.lt_add_of_pos_right (by positivity)
    rw [changes,if_neg go,if_pos (k.trans_le l)] at m
    rcases List.mem_append.mp m with b|b
    · obtain ⟨⟨z,c⟩,ok,w⟩ := List.mem_map.mp b
      simp at w; obtain ⟨rfl,rfl⟩ := w
      obtain ⟨zok,cok⟩ := first_support ok
      refine ⟨.right go zok, l.trans zok.range.1, mul_nonneg ?_ cok⟩
      rw [Node.left_rate go]
      linarith [v.rate_pos]
    · exact ⟨.left go (ih b).1,(ih b).2⟩
  | @right v h x go e ih =>
    rw [changes,if_neg go,if_neg (not_lt_of_ge e.range.1)] at m
    exact ⟨.right go (ih m).1,(ih m).2⟩

theorem transition_support {h v x} (e : Endpoint h v x) (go : ¬v.stop)
    {u : Node} {a : ℚ} (m : (u,a) ∈ transition h v x) :
    Endpoint h v u ∧ (u = x ∨ x.edge ≤ u.base) ∧ 0 ≤ a := by
  obtain ⟨⟨z,c⟩,ok,w⟩ := List.mem_map.mp m
  simp at w; obtain ⟨rfl,rfl⟩ := w
  have pos := (inv_pos.mpr (sub_pos.mpr (Node.rate_lt go))).le
  rcases List.mem_cons.mp ok with f|f
  · simp at f; obtain ⟨rfl,rfl⟩ := f
    exact ⟨e,Or.inl rfl,mul_nonneg pos (sub_nonneg.mpr (Node.rate_le _))⟩
  · obtain ⟨k,z,h⟩ := changes_support e f
    exact ⟨k,Or.inr z,mul_nonneg pos h⟩

#print axioms transition_total
#print axioms transition_support
end FinalT2.Path

