import RouteMatchingFHY

namespace SharpFlow.Tests.Ports.Numbered
open Finset FlowShop.Walk Search
set_option maxHeartbeats 600000

variable {n q d : ℕ}

abbrev Matchings (n q : ℕ) := Fin q → Equiv.Perm (Fin n)

def B (p : Matchings n q) (i j : Fin n) := ∑ k, if p k i = j then 1 else 0
def foldMatrix (p : Matchings n q) (i j : Fin n) := B p i j + B p j i

theorem row_sum (p : Matchings n q) (i : Fin n) :
    ∑ j, foldMatrix p i j = q + q := by
  simp only [foldMatrix,Finset.sum_add_distrib,B]
  congr 1
  · rw [Finset.sum_comm]
    simp
  · rw [Finset.sum_comm]
    simp only [Equiv.apply_eq_iff_eq_symm_apply]
    simp

def direct (p : Matchings n q) (k : ℕ) : Equiv.Perm (Fin n) :=
  if h : k < q then p ⟨k,h⟩
  else if h' : k-q < q then (p ⟨k-q,h'⟩).symm
  else Equiv.refl _

theorem front (p : Matchings n q) (k : Fin q) :
    direct p (Fin.castAdd q k).val = p k := by
  simp [direct,k.isLt]

theorem back (p : Matchings n q) (k : Fin q) :
    direct p (Fin.natAdd q k).val = (p k).symm := by
  simp [direct,k.isLt]

theorem matrix_eq (p : Matchings n q) (i j : Fin n) :
    (∑ k : Fin (q+q), if direct p k.val i = j then 1 else 0) = foldMatrix p i j := by
  rw [Fin.sum_univ_add]
  simp only [front,back,foldMatrix,B]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have iff : (p k).symm i = j ↔ p k j = i := (Equiv.symm_apply_eq (p k)).trans eq_comm
  simp only [iff]

end SharpFlow.Tests.Ports.Numbered


namespace SharpFlow.Tests.Ports.Numbered
open Finset FlowShop.Walk Search
set_option maxHeartbeats 850000

/-- Cohen's algorithm returns the leaf, hence the ordered list of
perfect matchings (Lemma 2.4 and Section 3). The spectrum field is
the bound for B + transpose B in the proof of FHY Proposition 4.2.
No inverse matching is provided as input to the implementation. -/
structure Provider where
  draw : ∀ n q, Matchings n q × ℕ
  constant : ℕ
  exponent : ℕ
  spectrum : ∀ n q : ℕ, 0 < n → 3 ≤ q →
    let A := foldMatrix (draw n q).1
    ∀ g, avg g = 0 → l2 (applyMatrix A (q+q) g) ≤ 2*Real.sqrt (2/((q+q:ℕ):ℝ))*l2 g
  cost : ∀ n q : ℕ, 0 < n → 3 ≤ q →
    (draw n q).2 ≤ constant * (n+q+1)^exponent

variable (H : Provider) {n d : ℕ}
def Provider.fold (self : Provider) (n q : ℕ) : Matrix (Fin n) × ℕ :=
  (foldMatrix (self.draw n q).1,(self.draw n q).2)

def Provider.make (self : Provider) (n d : ℕ) : Matrix (Fin n) × ℕ :=
  self.fold n (d/2)

theorem Provider.correct (self : Provider) (n d : ℕ)
    (hn : 0 < n) (even : Even d) (big : 6 ≤ d) :
    let out := self.make n d
    (∀ i j, out.1 i j = out.1 j i) ∧
    (∀ i, Even (out.1 i i)) ∧
    (∀ i, ∑ j, out.1 i j = d) ∧
    (∀ g, avg g = 0 → l2 (applyMatrix out.1 d g) ≤ 2*Real.sqrt (2/(d:ℝ))*l2 g) ∧
    out.2 ≤ self.constant * (n+d+1)^self.exponent := by
  obtain ⟨q,rfl⟩ := even
  rw [Provider.make,show (q+q)/2=q by omega]
  dsimp only [Provider.fold]
  refine ⟨fun _ _ => Nat.add_comm _ _,fun _ => ⟨_,rfl⟩,row_sum _,
    self.spectrum n q hn (by omega),?_⟩
  exact (self.cost n q hn (by omega)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

def directed (H : Provider) (n q k : ℕ) : Equiv.Perm (Fin n) :=
  direct (H.draw n q).1 k

def rotation (H : Provider) (n d : ℕ) (x : Fin n) (k : Fin d) : Fin n :=
  directed H n (d/2) k.val x

theorem transition_direct (even : Even d) (n : ℕ) :
    transition (rotation H n d) = applyMatrix (H.make n d).1 d := by
  obtain ⟨q,rfl⟩ := even
  funext g x
  simp only [transition,avg,Fintype.card_fin,applyMatrix,rotation,Provider.make,
    show (q+q)/2=q by omega]
  simp only [Provider.fold,directed]
  simp_rw [←matrix_eq, Nat.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

end SharpFlow.Tests.Ports.Numbered

namespace SharpFlow.Tests.Ports.Numbered
open Finset FlowShop.Walk Search
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable (H : Provider) {n d : ℕ}

/-- Empty fibres have no transition to compute. Outside this definition
    the caller pays for detecting and skipping empty fibres. -/
def raw (n d : ℕ) : Matrix (Fin n) × ℕ :=
  if n = 0 then (fun _ _ => 0,0) else H.make n d

theorem raw_input (even : Even d) (big : 6 ≤ d) (n : ℕ) :
    Input (raw H n d).1 d := by
  by_cases z : n = 0
  · subst n
    refine ⟨⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,?_⟩
    intro g _
    simp [l2,avg]
  obtain ⟨sym,_,rows,norm,_⟩ := H.correct n d (by omega) even big
  rw [raw,if_neg z]
  refine ⟨⟨rows,?_⟩,norm⟩
  intro j
  exact (sum_congr rfl (fun i _ => sym i j)).trans (rows j)

abbrev Cache (n : ℕ) := Array (Array (Fin n))

/-- Tabulate all forward and backward matchings. The cubic allowance
covers scanning an entire row to compute each position of the inverse. -/
def compile (n d : ℕ) : Cache n × ℕ :=
  if n = 0 then (#[],0) else
    let p := H.draw n (d/2)
    let rows := List.ofFn (fun k : Fin d =>
      (List.ofFn (fun x : Fin n => direct p.1 k.val x)).toArray)
    (rows.toArray,p.2 + 136*(n+d+1)^3)

def address (T : Cache n) (x : Fin n) (k : Fin d) :=
  T[k.val]?.bind fun row => row[x.val]?
def read (T : Cache n) (x : Fin n) (k : Fin d) :=
  (address T x k).getD x

theorem stored (x : Fin n) (k : Fin d) :
    address (compile H n d).1 x k = some (rotation H n d x k) := by
  have z : n ≠ 0 := by have := x.isLt; omega
  simp [address,compile,z,List.getElem?_ofFn,k.isLt,x.isLt,rotation,directed]

theorem read_eq (x : Fin n) (k : Fin d) :
    read (compile H n d).1 x k = rotation H n d x k := by
  rw [read,stored]; rfl

/-- Relabel the transition by the two inverse arrays supplied by the
    caller. With vertex numbers already available there are exactly two
    table reads and no conversion. With indexed, inverse dictionaries
    there are two additional reads. -/
def move {X : Type} (e : X ≃ Fin n) (T : Cache n) (x : X) (k : Fin d) :=
  e.symm (read T (e x) k)

def walk {X : Type} (e : X ≃ Fin n) (d : ℕ) :=
  move (d:=d) e (compile H n d).1

theorem bij {X : Type} (e : X ≃ Fin n) (k : Fin d) :
    Function.Bijective (fun x => walk H e d x k) := by
  unfold walk move
  simp_rw [read_eq]
  exact e.symm.bijective.comp ((direct (H.draw n (d/2)).1 k.val).bijective.comp e.bijective)

theorem fee (even : Even d) (big : 6 ≤ d) (n : ℕ) :
    (compile H n d).2 ≤ (H.constant+136)*(n+d+1)^(H.exponent+8) := by
  by_cases z : n = 0
  · simp [compile,z]
  rw [compile,if_neg z]
  dsimp only
  have bound : (H.draw n (d/2)).2 ≤ H.constant * (n+d+1)^H.exponent :=
    (H.correct n d (by omega) even big).2.2.2.2
  rw [Nat.add_mul]
  exact Nat.add_le_add (bound.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (by omega))))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))

theorem rotation_eq (h : Even d) (n : ℕ) :
    transition (rotation H n d) = applyMatrix (raw H n d).1 d := by
  by_cases z : n = 0
  · subst n
    funext g i
    exact Fin.elim0 i
  rw [raw,if_neg z]
  exact transition_direct H h n

end SharpFlow.Tests.Ports.Numbered
