import T4.Bridge

namespace FinalT4
variable {C V : Type} [Catalog C] [DecidableEq V] [DecidableEq C]
  (g : Formula C V) (x : V → Bool)

def original : Mac C V → Prop
  | .clause _ => False
  | _ => True

/-- Before the three readouts are inserted, the same assignment works
regardless of whether the clauses are mixed. -/
theorem before_rows (m : Mac C V) (hm : original m) : OK 6 (rows g x false m) := by
  cases m with
  | main v r =>
    cases hx : x v <;> simp [rows,OK,leg,hx,Apart,posEnd,negEnd] <;> split_ifs <;> simp
  | flip v a r =>
    cases hz : phase (x v) a <;> simp [rows,OK,leg,free,two,hz,Apart] <;> omega
  | fan v a i =>
    cases hz : phase (x v) a <;> simp [rows,OK,leg,free,hz,Apart]
  | tail v a i =>
    cases hz : phase (x v) a <;> simp [rows,OK,leg,free,hz,Apart]
  | a0 o | b0 o | a2 o | b2 o | mid o =>
    cases hz : truth g x o <;>
      simp [rows,OK,hz,Occ.a0,Occ.b0,Occ.a1,Occ.b1,Occ.a2,Occ.b2,Occ.v0,Occ.v2,Occ.u0,Occ.u2,
        Occ.w0,Occ.w2,Occ.t01,Occ.t12,Occ.c,Apart,supply,index]
  | path o =>
    cases hz : truth g x o <;> simp [rows,OK,hz,Occ.d,Occ.e,Occ.c,Apart]
  | clause c => contradiction

theorem before_readouts :
    Schedule (fun (m : {m : M g // original m.val}) (j : J g) => raw g m.val j) 6
      (fun m j => (clocked g x false m.val.val j.val).2) := by
  have eq : raw g = fun m j => (clocked g x false m.val j.val).1 :=
    funext fun m => funext (raw_eq g x false m)
  rw [eq]
  constructor
  · intro m j hp
    exact ((before_rows g x m.val.val m.property).2.1 _ (get_pos _ _ hp)).2.2
  · intro m j k ne hp hq
    exact (before_rows g x m.val.val m.property).sep (get_pos _ _ hp) (get_pos _ _ hq)
      (fun he => ne (Subtype.ext he))
  · intro j m n ne hp hq
    have u := (forward g x false m.val.val m.val.property _ (get_pos _ _ hp)).2
    have v := (forward g x false n.val.val n.val.property _ (get_pos _ _ hq)).2
    have hn : m.val.val ≠ n.val.val := fun he => ne (Subtype.ext (Subtype.ext he))
    have h : original m.val.val := m.property
    have k : original n.val.val := n.property
    by_cases e : ∃ o, j.val = Job.last o
    · obtain ⟨o,ho⟩ := e
      rw [ho] at u v
      simp only [cols,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at u v
      rcases u with u|u <;> rcases v with v|v
      · exact False.elim (hn (u.1.trans v.1.symm))
      · simp [v.1,original] at k
      · simp [u.1,original] at h
      · simp [u.1,original] at h
    · have same : cols g x false j.val = cols g x true j.val := by
        cases hj : j.val <;> try rfl
        rename_i o
        exact False.elim (e ⟨o,by assumption⟩)
      rw [same] at u v
      exact (cols_ok g x true (all_eight g x) j.val).sep u v hn

end FinalT4
