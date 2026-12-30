import T4.Rows
namespace FinalT4

variable {C V : Type} [Catalog C] [DecidableEq C] [DecidableEq V] (g : Formula C V)
  (x : V → Bool) (b : Bool)

def extra (o : Pos C) : Role → Tape (Mac C V)
  | .u => [(.a0 o,1,Occ.u0 (truth g x o)), (.a2 o,1,Occ.u2 (truth g x o))]
  | .v => [(.b0 o,1,Occ.v0 (truth g x o)), (.b2 o,1,Occ.v2 (truth g x o))]
  | .w => [(.b0 o,1,Occ.w0 (truth g x o)), (.b2 o,1,Occ.w2 (truth g x o))]

def supplied (j : Job C V) := ∃ r : Pos C × Role, supply g r.1 r.2 = j

open Classical in
noncomputable def extras (j : Job C V) : Tape (Mac C V) :=
  if h : supplied g j then extra g x h.choose.1 h.choose.2 else []

theorem extras_eq (o : Pos C) (d : Role) :
    extras g x (supply g o d) = extra g x o d := by
  have h : supplied g (supply g o d) := ⟨(o,d),rfl⟩
  have u := supply_inj g h.choose_spec
  rw [extras,dif_pos h,u.1,u.2]

def stem (v : V) (a : Bool) (i : Nat) : Tape (Mac C V) :=
  let z := phase (x v) a
  (src g v a i,3,leg z) ::
    (if i < 2*k g v then [(.fan v a i,1,free z + 1)] else [])

noncomputable def cols : Job C V → Tape (Mac C V)
  | .port v a i => stem g x v a i ++ extras g x (.port v a i)
  | .tap v a r =>
    let z := phase (x v) a
    [(partner v a r,3,leg z),(.flip v a r,2,two z r),(.fan v a (r/2),1,ext z r)]
  | .hub v r => [(.flip v true r,3,leg (x v)),(.flip v false r,3,leg (!x v))]
  | .inner v a i =>
    let z := phase (x v) a
    [(.fan v a i,3,leg z),(.tail v a i,3,free z)]
  | .c0 o => [(.a0 o,3,Occ.a0 (truth g x o)),(.b0 o,3,Occ.b0 (truth g x o))]
  | .c2 o => [(.a2 o,3,Occ.a2 (truth g x o)),(.b2 o,3,Occ.b2 (truth g x o))]
  | .a1 o => [(.mid o,3,Occ.a1 (truth g x o)),(.b0 o,1,Occ.t01 (truth g x o))]
  | .b1 o => [(.mid o,3,Occ.b1 (truth g x o)),(.a2 o,2,Occ.t12 (truth g x o))]
  | .first o => [(.a0 o,2,Occ.c (truth g x o)),(.path o,4,Occ.d (truth g x o))]
  | .last o => [(.path o,2,Occ.e b (truth g x o)),(.clause o.1,2,readTime g x b o)]

omit [Catalog C] [DecidableEq C] [DecidableEq V] in
theorem phase_sign (o : Pos C) (d : Role) :
    phase (x (g o.1 o.2).1) (sign g o d) =
    if d = .u then truth g x o else !(truth g x o) := by
  cases d <;> cases h : (g o.1 o.2).2 <;> simp [sign,phase,truth,lit,h]

theorem port_ok (o : Pos C) (d : Role) : OK (horizon b) (cols g x b (supply g o d)) := by
  have ht : 6 ≤ horizon b := by cases b <;> decide
  change OK (horizon b) (stem g x (g o.1 o.2).1 (sign g o d) (index g o d) ++
    extras g x (supply g o d))
  rw [extras_eq,stem]
  simp only [phase_sign,if_pos (index_lt g o d)]
  cases d <;> cases hz : truth g x o <;>
    simp [OK,extra,leg,free,Occ.u0,Occ.u2,Occ.v0,Occ.v2,Occ.w0,Occ.w2,Apart,src,hz] <;>
    split_ifs <;> simp <;> omega

theorem cols_ok (h : Fits g x b) (j : Job C V) : OK (horizon b) (cols g x b j) := by
  have ht : 6 ≤ horizon b := by cases b <;> decide
  cases j with
  | port v a i =>
    by_cases hs : supplied g (.port v a i)
    · obtain ⟨⟨o,d⟩,he⟩ := hs
      rw [← he]
      exact port_ok g x b o d
    · simp only [cols,extras,dif_neg hs,List.append_nil,stem]
      cases hz : phase (x v) a <;> split_ifs <;> simp [OK,leg,free,src,hz,Apart] <;>
        try split_ifs <;> simp
      all_goals omega
  | tap v a r =>
    cases hz : phase (x v) a <;> simp [cols,hz,OK,partner,leg,free,ext,two,Apart] <;> omega
  | hub v r => cases hz : x v <;> simp [cols,hz,OK,leg,Apart] <;> omega
  | inner v a i => cases hz : phase (x v) a <;> simp [cols,hz,OK,leg,free,Apart] <;> omega
  | c0 o | c2 o | a1 o | b1 o | first o =>
    cases hz : truth g x o <;> simp [cols,hz,OK,Occ.a0,Occ.b0,Occ.a1,Occ.b1,Occ.a2,Occ.b2,
      Occ.c,Occ.d,Occ.t01,Occ.t12,Apart] <;> omega
  | last o =>
    obtain ⟨hr,hp⟩ := read_valid g x b h o
    have he := (Occ.path_ok b (truth g x o)).2.2.1
    simp [cols,OK,hr,hp,show Occ.e b (truth g x o)+2 ≤ horizon b from he]

end FinalT4
