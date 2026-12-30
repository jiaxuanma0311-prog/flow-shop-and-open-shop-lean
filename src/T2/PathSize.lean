import T2.PathGenerator
namespace FinalT2.Path
open List

theorem pad_length {J s : ℕ} (h : s ≤ J) (xs : List ℕ) :
    (pad J s xs).length = s := by
  let all := List.range J
  let f := fun i => xs.contains i
  let used := all.filter f
  let missing := all.filter (! f ·)
  let extra := missing.take (s-used.length)
  let ys := all.filter (fun i => f i || extra.contains i)
  have split : J = used.length + missing.length := by
    simpa only [all,length_range] using (List.length_eq_length_filter_add (l:=all) f)
  have extraLen : extra.length = s - used.length := by
    unfold extra
    rw [length_take,min_eq_left (by omega)]
  have du : used.Nodup := (nodup_range).filter _
  have de : extra.Nodup := ((nodup_range).filter _).take
  have dis : List.Disjoint used extra := by
    intro x hx he
    have u := (mem_filter.mp hx).2
    have v := (mem_filter.mp (mem_of_mem_take he)).2
    simp [u] at v
  have sub : used ++ extra ⊆ ys := by
    intro x hx
    simp only [ys,mem_filter,Bool.or_eq_true,contains_iff_mem]
    rcases mem_append.mp hx with u|e
    · exact ⟨(mem_filter.mp u).1,Or.inl (mem_filter.mp u).2⟩
    · exact ⟨(mem_filter.mp (mem_of_mem_take e)).1,Or.inr e⟩
  have le := (List.subperm_of_subset (List.nodup_append.mpr ⟨du,de,dis⟩) sub).length_le
  rw [length_append,extraLen] at le
  change (ys.take s).length = s
  rw [length_take,min_eq_left (by omega)]

theorem positions (P : ℕ) {a : ℕ} (h : a ≤ P) : 4^a ≤ 2^depth P := by
  rw [show (4:ℕ)=2^2 by rfl,←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul_left 2 h).trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ treeFactor))

def path (P : ℕ) (hp : 2 ≤ P) (port : PortMap) (a : Fin (P+1))
    (u : Fin (2^seedBits P)) (i : Fin (4^a.val)) : ℕ :=
  (generated P hp port (4^a.val) u)[i.val]'(by
    unfold generated; rw [pad_length (positions P (by omega : a.val ≤ P))]; exact i.isLt)

theorem output_path (P : ℕ) (hp : 2 ≤ P) (port : PortMap) (a : Fin (P+1))
    (u : Fin (2^seedBits P)) :
    StrictMono (path P hp port a u) ∧ ∀ i, path P hp port a u i < 2^depth P := by
  let x := raw P hp port (4^a.val) u.val
  obtain ⟨sorted,rng⟩ := pad_sorted (2^depth P) (4^a.val) x
  constructor
  · intro i j ij
    unfold path generated
    exact (List.pairwise_iff_getElem.mp sorted) i.val j.val _ _ ij
  · intro i; exact rng _ (List.getElem_mem _)

theorem seed_length (P : ℕ) (large : Large P) :
    seedBits P ≤ (1+2*treeFactor+(treeFactor+1)*(25+13*60*200000*cols))*P := by
  have g₀ : 0 < g P := lt_of_lt_of_le (by decide : 0 < 1000) large
  have h : (P-1).log2 ≤ P.log2 := by
    by_cases e : P-1=0
    · rw [e]; exact (Nat.log2_le_self _).trans (Nat.zero_le _)
    have t := ((Nat.log2_self_le e).trans (Nat.sub_le P 1)).trans_lt Nat.lt_log2_self
    exact Nat.le_of_lt_succ (Nat.lt_of_not_ge (fun u => not_le.mpr t (Nat.pow_le_pow_right (by decide) u)))
  have le : (P-1).log2+1 ≤ 200000*g P := by
    unfold Large g denominator at *
    omega
  have fr : freshBits P ≤ g P*(25+13*60*200000*cols) := by
    unfold freshBits walk
    have mul := Nat.mul_le_mul_right cols (Nat.mul_le_mul_left (13*60) le)
    linarith
  have fit : g P ≤ P := (Nat.div_le_self _ _).trans (Nat.log2_le_self _)
  have use : blocks P * g P ≤ (treeFactor+1)*P := by
    rw [blocks,Nat.add_mul,one_mul,depth,Nat.add_mul treeFactor 1,one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) fit
  have bound : blocks P*freshBits P ≤ (treeFactor+1)*P*(25+13*60*200000*cols) :=
    (Nat.mul_le_mul_left (blocks P) fr).trans (by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ use)
  unfold seedBits depth
  linarith [Nat.log2_le_self P]

#print axioms output_path
#print axioms seed_length
end FinalT2.Path

