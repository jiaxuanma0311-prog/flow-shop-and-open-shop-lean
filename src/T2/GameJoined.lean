import T2.GameRows

namespace FinalT2.GamePaper
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work Build
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 9300
set_option maxRecDepth 5500

def nodeIndex (n q d : ℕ) [Fact q.Prime] : Index (Table.Node n q d) :=
  ((Index.fin (n+1)).prod (Index.fin (d+1))).sum
    (((Index.fin n).prod (Index.fin (d+2))).sum
    (((Index.field q).sum (Index.fin (d+1))).prod (Index.fin (d+2))))

def opIndex (n q d : ℕ) [Fact q.Prime] : Index (Table.Op n q d) :=
  (Index.bool.prod ((Index.fin n).prod (Index.fin (d+1)))).sum
    (((Index.field q).sum (Index.fin (d+1))).prod (Index.fin (d+1)))

def allIndex (n q d : ℕ) [Fact q.Prime] {I J : Type} (i : Index I) (j : Index J) :
    Index (Table.Tape I J n q d) :=
  let f := Index.field q
  (i.sum (((j.prod (nodeIndex n q d)).prod f).sum
    ((j.prod (opIndex n q d)).prod (f.prod f)))).opt

variable {M : Bundle} {u a A C k q d : ℕ} [Fact q.Prime]
  {s : State M (u^8) a} [DecidableEq M.X] [DecidableEq M.E] [DecidableEq s.P.I]
  [DecidableEq M.S] [DecidableEq s.P.J]
  (b : Data s) (D : Work.Decoder (length (u^8) a) (u^8) A C k (M.S × Bool))
  (U : Physical D) (ht : 16 ≤ u^8) (ha : 225 ≤ a)

abbrev Pads (s : State M (u^8) a)
    (D : Work.Decoder (length (u^8) a) (u^8) A C k (M.S × Bool)) (q d : ℕ) :=
  Table.ChipTape (Batch.guardedLength s.P D) D.D s.P.J q d

def padsIndex (s : State M (u^8) a)
    (D : Work.Decoder (length (u^8) a) (u^8) A C k (M.S × Bool))
    (q d : ℕ) [Fact q.Prime] : Index (Pads s D q d) :=
  allIndex _ q d (Index.layout _ _ D.query s.J) D.query

def strip (e : M.E) (r : s.P.I × D.D.R) :=
  b.chip D ht ha U.key (M.game.left e) (⟨e,rfl⟩,r.1) r.2

noncomputable def joined (dim : d < q) :
    Row (b.pack D ht ha).decoder D.number q d (Pads s D q d) s.P.J where
  net e r := Table.arithmetic (strip b D U ht ha e r) q d
  yes := Table.yes
  sym := Table.symbol
  ref := Table.output _ d
  common := s.P.net.bits
  letter := Check.onehot _
  sound := by
    intro e r z ok
    obtain ⟨a,v,h,m,eq⟩ := Table.extract (strip b D U ht ha e r) dim ok
    exact ⟨a,v,h,m,fun j k => funext (eq j k)⟩
  complete := by
    intro e r a v h
    obtain ⟨z,ok,m,eq⟩ := Table.insert (strip b D U ht ha e r) dim (r:=a) (s:=v) h
    exact ⟨z,ok,m,fun j k => funext (eq j k)⟩

def maskJoined (dim : d < q) (e : M.E) (r : s.P.I × D.D.R) :
    Mask ((joined b D U ht ha dim).net e r) := by
  letI := D.eqJ
  have m := b.chipMask D U.key ht ha (provide b U ht ha)
    (M.game.left e) (⟨e,rfl⟩,r.1) r.2
  exact Table.mask _ _ d m

omit [DecidableEq M.X] [DecidableEq M.E] [DecidableEq s.P.I]
      [DecidableEq M.S] [DecidableEq s.P.J] in
theorem sizeJoined (ht : 16 ≤ u^8) (ha : 225 ≤ a)
    (bits : degree (length (u^8) a) A + 4 ≤ u^8)
    (hd : d+2 ≤ u^8) (hq : q ≤ (u^8)^3) :
    Fintype.card (Pads s D q d) ≤ (u^8)^(a+1) := by
  have hJ : Fintype.card D.D.J ≤ (u^8)^(a-12) := by
    have h := D.qsmall
    unfold length at h
    apply (Nat.pow_le_pow_iff_left (by decide : 64 ≠ 0)).mp
    rw [←pow_mul]
    exact h.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have I := Chip.count (d:=degree (length (u^8) a) A) ht ha (Batch.length_ok (P:=s.P) D ha ht bits)
    (Bundle.Apply.shrink ha ht D.D.queries) (by omega) s.P
  exact Table.tape (n:=degree (length (u^8) a) A + 1) ht ha (by omega) hd hq I hJ

#print axioms maskJoined
#print axioms sizeJoined
#print axioms joined
end FinalT2.GamePaper
