import UniformWorkCheckBase

namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform.Registers
open CheckWork
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {D : Class} {m : Native D}


private theorem clock_log_step (n i : Nat) :
    (if 2^(i+1) ≤ n then i+1 else min i n.log2) = min (i+1) n.log2 := by
  by_cases e : n = 0
  · subst n
    have p := Nat.two_pow_pos (i+1)
    rw [if_neg (by omega),Nat.log2_zero,Nat.min_zero,Nat.min_zero]
  have p := Nat.log2_lt (n:=n) (k:=i+1) e
  split <;> omega

private theorem bounded_log (h : CheckOps m) {n : W → Nat} {u : W → W} {b : Nat → Nat}
    (hu : m.poly u) (hn : m.poly (fun s => W.nat (n s))) (hb : Small b)
    (bound : ∀ s, n s ≤ b (u s).mass) :
    m.poly (fun s => W.nat (n s).log2) := by
  let F := fun s i => W.pair (.nat (2^(i+1))) (.nat (min i (n s).log2))
  have left := m.left (m.right m.identity)
  have nxt := m.add (m.right (m.left m.identity)) (m.const (.nat 1))
  have test := m.le left (m.compose (m.left (m.left m.identity)) hn)
  have step := m.pair (m.mul left (m.const (.nat 2)))
    (m.branch test nxt (m.right (m.right m.identity)))
  have start : m.poly (fun s => F s 0) := by
    simp only [F,Nat.zero_min]
    exact m.const _
  have looped := h.loop (F:=F) (n:=n)
    (hb.add (hb.add (hb.add (Small.const 6)))) hu hn start step (by
      intro s i _
      simp only [F,W.fst,W.snd,W.num,W.ok,decide_eq_true_eq,clock_log_step,
        ←Nat.pow_succ]
      have e := congrArg W.nat (clock_log_step (n s) i)
      split at e <;> rename_i he <;> simp only [he,↓reduceIte,e]) (by
      intro s i hi
      change i ≤ n s at hi
      have e := bound s
      have q := Nat.log2_le_self (min i (n s).log2)
      simp only [F,W.mass,Nat.log2_two_pow]
      omega)
  have r := m.right looped
  simp only [F,W.snd,min_eq_right (Nat.log2_le_self _)] at r
  exact r

theorem check_log (h : CheckOps m) {u : W → W} (hu : m.poly u) :
    m.poly (fun s => W.nat (u s).list.length.log2) :=
  bounded_log h hu (m.len hu) Small.par (fun s => ((u s).len_bound).trans
    (Nat.le_add_right _ _))

theorem check_array_bound (xs : List Nat) (v : Nat) (hv : ∀ x ∈ xs, x.log2 ≤ v) :
    (seq (xs.map W.nat)).mass ≤ xs.length * (v + 3) + 1 := by
  induction xs with
  | nil => simp only [List.map_nil,seq,W.mass,List.length_nil,Nat.zero_mul]
           exact Nat.le_refl _
  | cons a xs ih =>
    have b := hv a (by simp)
    have c := ih (by intros; apply hv; simp_all)
    simp only [List.map_cons,seq,W.mass,List.length_cons,Nat.succ_mul]
    omega

theorem check_range (h : CheckOps m) {n : W → Nat} {u : W → W} {b : Nat → Nat}
    (hu : m.poly u) (hn : m.poly (fun s => W.nat (n s))) (hb : Small b)
    (bound : ∀ s, n s ≤ b (u s).mass) :
    m.poly (fun s => seq ((List.range (n s)).map W.nat)) := by
  refine h.loop (F:=fun _ i => seq ((List.range i).map W.nat)) (n:=n)
    (hb.add ((hb.mul (hb.add (Small.const 3))).add (Small.const 1))) hu hn
    (m.const .nil) (m.cat (m.right m.identity)
      (m.pair (m.right (m.left m.identity)) (m.const .nil))) ?_ ?_
  · intro s i _
    simp only [W.fst,W.snd,W.list,list_seq,List.range_succ,List.map_append,
      List.map_cons,List.map_nil]
  · intro s i hi
    change i ≤ n s at hi
    have e := bound s
    have r := check_array_bound (List.range i) (b (u s).mass)
      (fun x hx => (Nat.log2_le_self x).trans ((Nat.le_of_lt (List.mem_range.mp hx)).trans
        (hi.trans e)))
    rw [List.length_range] at r
    exact Nat.add_le_add e (r.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (hi.trans e)) _))

theorem check_unary (h : CheckOps m) {n : W → Nat} {u : W → W} {b : Nat → Nat}
    (hu : m.poly u) (hn : m.poly (fun s => W.nat (n s))) (hb : Small b)
    (bound : ∀ s, n s ≤ b (u s).mass) :
    ∃ f : W → W, m.poly f ∧ ∀ s, (f s).list.length = n s :=
  ⟨_,check_range h hu hn hb bound,fun s => by simp⟩

private theorem dim_bound {u : W → W} (d : Dim) :
    ∃ b : Nat → Nat, Small b ∧ ∀ s, d.val (u s).list.length ≤ b (u s).mass := by
  obtain ⟨k,t⟩ := d.small
  exact ⟨_, Small.par.pow k,fun s => (t _).trans (Nat.pow_le_pow_left
    (Nat.add_le_add_right (u s).len_bound _) _)⟩

theorem check_dim (h : CheckOps m) {u : W → W} (hu : m.poly u) (d : Dim) :
    m.poly (fun s => W.nat (d.val (u s).list.length)) := by
  induction d with
  | lit a => exact m.const (.nat a)
  | param => exact m.add (m.len hu) (m.const (.nat 2))
  | add _ _ a b => exact m.add a b
  | mul _ _ a b => exact m.mul a b
  | pred _ a => exact m.sub a (m.const (.nat 1))
  | cover d a =>
    obtain ⟨b,hb,t⟩ := dim_bound (u:=u) d
    have lg := bounded_log h hu a hb t
    obtain ⟨f,hf,eq⟩ := check_unary h hu lg hb
      (fun s => (Nat.log2_le_self _).trans (t s))
    have x := m.mul (check_pow h hf) (m.const (.nat 2))
    simp only [W.num,eq,←Nat.pow_succ] at x
    exact x
  | power d k a =>
    induction k with
    | zero =>
      simp only [Dim.val,Nat.pow_zero]
      exact m.const (.nat 1)
    | succ k ih =>
      have t := m.mul ih a
      simp only [Dim.val,W.num,←Nat.pow_succ] at t
      exact t

theorem check_indices (h : CheckOps m) {u : W → W} (hu : m.poly u) (d : Dim) :
    m.poly (fun s => seq ((List.range (d.val (u s).list.length)).map W.nat)) := by
  obtain ⟨b,hb,t⟩ := dim_bound (u:=u) d
  exact check_range h hu (check_dim h hu d) hb t

end SharpFlow.Advice.Eliminate.UniformWork
