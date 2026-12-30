import T4.Cols

namespace FinalT4
variable {C V : Type} [Catalog C] [DecidableEq C] [DecidableEq V] (g : Formula C V)
  (x : V → Bool) (b : Bool)

theorem extras_mem (o : Pos C) (d : Role) {e} (he : e ∈ extra g x o d) :
    e ∈ cols g x b (supply g o d) := by
  exact List.mem_append_right _ (by rw [extras_eq g x o d]; exact he :
      e ∈ extras g x (supply g o d))

theorem at_supply (o : Pos C) (d : Role) :
    ∀ e ∈ extra g x o d, e ∈ cols g x b (supply g o d) :=
  fun _ => extras_mem g x b o d

theorem forward (m : Mac C V) (hm : mLive g m) :
    ∀ e ∈ rows g x b m, jLive g e.1 ∧ (m,e.2) ∈ cols g x b e.1 := by
  cases m with
  | main v r =>
    change r ≤ 4*k g v at hm
    simp only [rows,List.forall_mem_cons,List.forall_mem_nil,and_true]
    constructor
    · cases r with
      | zero => simp [posEnd,jLive,cols,stem,src,phase]
      | succ r => simp [posEnd,jLive,cols,partner,phase]; omega
    · by_cases hr : r=4*k g v
      · simp [negEnd,hr,jLive,cols,stem,src,phase]
      · simp [negEnd,hr,jLive,cols,partner,phase]; omega
  | flip v a r => cases a <;> simp [rows,jLive,cols,phase,hm,show r < 4*k g v from hm]
  | fan v a i =>
    change i < 2*k g v at hm
    have e : (2*i+1)/2=i := by omega
    have f : (2*i+1)%2=1 := by omega
    simp [rows,jLive,cols,stem,hm,ext,e,f]; omega
  | tail v a i =>
    change i < 2*k g v at hm
    simp [rows,jLive,cols,stem,src,hm]; omega
  | a0 o | b0 o | a2 o | b2 o =>
    have hu := at_supply g x b o .u
    have hv := at_supply g x b o .v
    have hw := at_supply g x b o .w
    simp only [extra,List.forall_mem_cons,List.forall_mem_nil,and_true] at hu hv hw
    simp [rows,supply_live,hu.1,hu.2.1,hv.1,hv.2.1,hw.1,hw.2.1]
    all_goals simp [jLive,cols]
  | mid o | path o | clause o => simp [rows,jLive,cols]

theorem backward (j : Job C V) (hj : jLive g j) :
    ∀ e ∈ cols g x b j, mLive g e.1 ∧ (j,e.2) ∈ rows g x b e.1 := by
  cases j with
  | port v a i =>
    change i ≤ 2*k g v at hj
    intro e he
    rcases List.mem_append.mp he with he|he
    · rw [stem] at he
      rcases List.mem_cons.mp he with rfl | he
      · cases i with
        | zero => cases a <;> simp [src,mLive,rows,phase,posEnd,negEnd]
        | succ i => simp [src,mLive,rows]; omega
      · split_ifs at he with h
        · obtain rfl := List.mem_singleton.mp he
          simp [mLive,rows,h]
        · contradiction
    · by_cases hs : supplied g (.port v a i)
      · obtain ⟨⟨o,d⟩,hu⟩ := hs
        change supply g o d = _ at hu
        rw [← hu,extras_eq] at he
        rw [← hu]
        cases d <;> simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at he <;>
          rcases he with rfl|rfl <;> simp [mLive,rows]
      · simp [extras,hs] at he
  | tap v a r =>
    change r < 4*k g v at hj
    simp only [cols,List.forall_mem_cons,List.forall_mem_nil,and_true]
    refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩,by simp⟩
    · cases a
      · simp [partner,mLive,rows,negEnd,phase,Nat.ne_of_lt hj]; omega
      · simp [partner,mLive,rows,posEnd,phase]; omega
    · exact hj
    · simp [rows]
    · change r/2 < 2*k g v; omega
    · rcases (show r%2=0 ∨ r%2=1 by omega) with h|h
      · simp [rows,ext,h,show 2*(r/2) = r by omega]
      · simp [rows,ext,h,show 2*(r/2)+1 = r by omega]
  | hub v r => simp [cols,mLive,rows,phase,show r < 4*k g v from hj]
  | inner v a i => simp [cols,mLive,rows,show i < 2*k g v from hj]
  | c0 o | c2 o | a1 o | b1 o | first o => simp [cols,mLive,rows]
  | last o =>
    obtain ⟨c,i⟩ := o
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> simp [cols,mLive,rows]

end FinalT4
