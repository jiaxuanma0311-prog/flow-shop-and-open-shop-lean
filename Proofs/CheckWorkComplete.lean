import CheckWorkSim

namespace SharpFlow.Advice.Eliminate.CheckWork
open FlowShop.CurrentPaths.Seed.Existence Sampling
set_option exponentiation.threshold 3000
set_option maxRecDepth 4000
set_option maxHeartbeats 700000

def valid (i : ℕ) (x : Bits) : Prop :=
  ¬ ∃ w : Bits, w.length = numY i ∧ check i x w = true

theorem check_complete (i : ℕ) (x : Bits) :
    valid i x ↔ ∃ f : Letters i, Stores x f ∧ (S i).goodTable (oldX i f) := by
  constructor
  · intro ok
    have clean : missing (R i * W i) (A i) x = 0 := by
      by_contra hn
      exact ok ⟨List.replicate (numY i) false,List.length_replicate,by rw [check,if_neg hn]⟩
    obtain ⟨f,hf⟩ := (guard_iff _ _ _).mp clean
    refine ⟨f,hf,?_⟩
    by_contra bad
    obtain ⟨d,hd⟩ := (certificate (W:=W i) (width:=Q i)
      ((S i).table (oldX i f)) (by omega : 0 < i+2)).mp bad
    obtain ⟨g,hg⟩ := desc_onto i d
    obtain ⟨len,hw,ha⟩ := evidence_spec i g d.2.1
    refine ok ⟨_,len,?_⟩
    rw [check,if_pos clean,if_pos ((guard_iff _ _ _).mpr ⟨g,hw⟩),test_iff hf hw,ha,hg]
    exact hd
  · rintro ⟨f,hf,good⟩ ⟨w,_,bad⟩
    rw [check,if_pos ((guard_iff _ _ _).mpr ⟨f,hf⟩)] at bad
    split at bad
    next pass =>
      obtain ⟨g,hg⟩ := (guard_iff _ _ _).mp pass
      exact (certificate ((S i).table (oldX i f)) (by omega : 0 < i+2)).mpr
        ⟨desc i g (endBits i w),(test_iff hf hg).mp bad⟩ good
    next => contradiction

theorem transfer_old (i : ℕ) (x : Bits) :
    valid i x ↔ ∃ f : Letters i, Stores x f ∧
      ¬ ∃ w : Bits, w.length = (S i).proofBits ∧ (S i).check (oldX i f) w = true := by
  rw [check_complete]
  apply exists_congr
  intro f
  rw [(S i).check_complete,(oldX_ok i f).2,eq_self,true_and]

def newLetters (i : ℕ) (h : (S i).Addr → (S i).A) : Letters i :=
  fun p =>
    let z : Fin (R i) × Fin (W i) := finProdFinEquiv.symm p
    letterIndex i (h ((rowIndex i).symm z.1,z.2))

theorem new_old (i : ℕ) (h : (S i).Addr → (S i).A) :
    oldX i (newLetters i h) = encodeMap h := by
  unfold oldX
  apply congrArg encodeMap
  funext a
  simp only [symbol,newLetters,pair,Equiv.symm_apply_apply]

theorem from_old (i : ℕ) (x : Bits) (good : ¬ ∃ w : Bits, w.length = (S i).proofBits ∧
    (S i).check x w = true) :
    ∃ f : Letters i, oldX i f = x ∧ (pack f).length = numX i ∧ valid i (pack f) := by
  have hx := ((S i).check_complete x).mp good
  let h := (parse x : (S i).Addr → (S i).A)
  have map : encodeMap h = x := beq_iff_eq.mp hx.1
  let f := newLetters i h
  have eq : oldX i f = x := (new_old i h).trans map
  refine ⟨f,eq,pack_len _,(check_complete i _).mpr ⟨f,?_,by rw [eq]; exact hx.2⟩⟩
  simpa only [List.append_nil] using stores_pack f []

theorem exists_good (i : ℕ) : ∃ x : Bits, x.length = numX i ∧ valid i x := by
  obtain ⟨x,_,clean,ok⟩ := (S i).encoded_good
  obtain ⟨f,_,l,h⟩ := from_old i x (((S i).check_complete x).mpr ⟨clean,ok⟩)
  exact ⟨pack f,l,h⟩

end SharpFlow.Advice.Eliminate.CheckWork
