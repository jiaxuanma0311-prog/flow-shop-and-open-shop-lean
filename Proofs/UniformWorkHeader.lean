import UniformWorkSlice
import GapGameTrackBoundsSplit
namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000

variable {D : Class} {m : Native D}

open Closing Closing.Codec

theorem bits_cons (b : Bool) (xs : Bits) : bits (b::xs) = .pair (.bit b) (bits xs) := rfl
theorem bits_length (xs : Bits) : (bits xs).list.length = xs.length := by
  simp [bits]

theorem bits_back (xs : Bits) : (bits xs).list.map W.ok = xs := by
  simp only [bits,codeList_read,List.map_map]
  exact List.map_id _

theorem bits_take (xs : Bits) (k : Nat) : seq ((bits xs).list.take k) = bits (xs.take k) := by
  simp only [bits,codeList,list_seq,List.map_take]

theorem bits_drop (xs : Bits) (k : Nat) : seq ((bits xs).list.drop k) = bits (xs.drop k) := by
  simp only [bits,codeList,list_seq,List.map_drop]

private theorem stop (xs : Bits) :
    ((bits xs).list.idxOf (.bit false) < xs.length ↔ (Codec.count xs).isSome) ∧
    (∀ n y, Codec.count xs = some (n,y) →
      (bits xs).list.idxOf (.bit false) = n ∧ xs.drop (n+1) = y) := by
  induction xs with
  | nil => simp [bits,Codec.count]
  | cons b xs ih =>
    rw [bits_cons,show (W.pair (.bit b) (bits xs)).list = .bit b :: (bits xs).list from rfl,
      List.idxOf_cons,List.length_cons]
    cases b with
    | false =>
      simp [Codec.count]
    | true =>
      have ne : (W.bit true == W.bit false) = false := by decide
      simp only [ne,Bool.cond_false,Nat.add_lt_add_iff_right,Codec.count,Option.isSome_map]
      refine ⟨ih.1.trans (by cases Codec.count xs <;> rfl),?_⟩
      intro n y h
      obtain ⟨⟨k,t⟩,read,out⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj out
      obtain ⟨a,c⟩ := ih.2 k t read
      exact ⟨congrArg Nat.succ a,c⟩

/-- The unary index stays available as an explicit list, so it can
drive bounded searches. The zero terminator must actually occur. -/
theorem header_program {g : W → W} (hg : m.poly g) :
    ∃ p, m.poly p ∧ ∀ xs : Bits, p (bits xs) =
      match xs with
      | [] => W.bit false
      | b::ys =>
        match Codec.count ys with
        | none => W.bit false
        | some (n,t) => g (.pair (.bit b) (.pair (bits (ys.take n)) (bits t))) := by
  have xs := m.right m.identity
  have idx := m.pos (m.const (.bit false)) xs
  have ok := m.lt idx (m.len xs)
  have arg := m.pair (m.left m.identity) (m.pair (slice_take xs idx)
    (slice_drop xs (m.add idx (m.const (.nat 1)))))
  refine ⟨_,m.branch ok (m.compose arg hg) (m.const (.bit false)),?_⟩
  rintro (_|⟨b,ys⟩)
  · rfl
  change (if (W.bit (decide ((bits ys).list.idxOf (.bit false) < (bits ys).list.length))).ok then
      g (.pair (.bit b) (.pair (seq ((bits ys).list.take ((bits ys).list.idxOf (.bit false))))
        (seq ((bits ys).list.drop ((bits ys).list.idxOf (.bit false) + 1))))) else .bit false) =
    match Codec.count ys with
    | none => W.bit false
    | some (n,t) => g (.pair (.bit b) (.pair (bits (ys.take n)) (bits t)))
  rw [bits_length,bits_take,bits_drop]
  simp only [W.ok,decide_eq_true_eq,(stop ys).1]
  cases hc : Codec.count ys with
  | none => rfl
  | some a =>
    obtain ⟨n,t⟩ := a
    obtain ⟨idxeq,drop⟩ := (stop ys).2 n t hc
    rw [idxeq,drop]
    rfl

theorem unary_available {ys t : Bits} {n : Nat} (h : Codec.count ys = some (n,t)) :
    (bits (ys.take n)).list.length = n := by
  rw [bits_length,List.length_take,Reader.count_rewind h,List.length_append,unary_length]
  omega

end SharpFlow.Advice.Eliminate.UniformWork
