import GapGameApplyChip
namespace FlowShop.Game.Projection.Bundle.Apply
open Classical SharpFlow.Advice.Eliminate.Literature
noncomputable section
set_option synthInstance.maxSize 1600
set_option maxHeartbeats 700000
variable {M : Bundle} {u a : ℕ} {p : Parameters}

theorem incoming {R J A Z : Type} [Fintype R] [Fintype J]
    (D : M.game.Decoder R J A Z) (graphs : FHYGraph) (hu : 16 ≤ u) :
    ∃ walk : ∀ y, D.compose.Incoming y → Port u → D.compose.Incoming y,
      (∀ y r, Function.Injective (fun i => walk y i r)) ∧
      ∀ y (f : D.compose.Incoming y → ℝ), avg f = 0 →
        avg (fun i => avg (fun r => f (walk y i r)) ^ 2) ≤
          1 / ((u:ℝ)^8)^2 * avg (fun i => f i ^2) := by
  choose walk perm gap using fun y => lower_degree graphs (D.compose.Incoming y) u hu
  exact ⟨walk,perm,gap⟩

/-- The compact predicate, full left coverage, and the small actual
    alphabet are simultaneously maintained at each scale. -/
def Maintained (M : Bundle) (u a : ℕ) := Covered M ∧ Nonempty (Tight M u a)

theorem step (graphs : FHYGraph) (provide : Available p) (ok : p.Fits a)
    (large : minimum p a ≤ u) (init : Maintained M (u^8) a)
    (hl : M.game.LocalSizes (u^8) a) :
    ∃ r : M.Input u a (overhead a p.A), Maintained (r.next (available large).1) u a := by
  obtain ⟨hu,ht,hstart⟩ := available large
  obtain ⟨cov,⟨P⟩⟩ := init
  obtain ⟨D,l,bin,L,small,wires⟩ := P.use ok ht hstart cov
    ((step_size large).trans (Nat.pow_le_pow_right (by omega) (by decide))) provide
  let d := degree (length (u^8) a) p.A
  have ds : d+4 ≤ u^4 := step_size large
  have sz : Fintype.card D.S ≤ (u^8)^(d+1) := by
    have c:=Fintype.card_le_of_injective _ bin.injective
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at c
    exact c.trans (Nat.pow_le_pow_left (by omega) _)
  obtain ⟨q,prime,lo,hi,_⟩ := local_field hu D.S sz
  letI : Fact q.Prime := ⟨prime⟩
  letI : Nonempty P.I := ⟨P.net.o⟩
  obtain ⟨walk,perm,gap⟩ := incoming L.decoder graphs hu
  have nq := shrink ok.1 ht D.queries
  let r : M.Input u a (overhead a p.A) :=
    { R := P.I × D.R, J := D.J, A := D.S, Z := L.Used
      D := L.decoder
      good := P.toCompact.glue L.decoder (fun z => z.val.1) (fun _ _ _ => rfl) (L.perfect cov)
      dec := P.toCompact.transfer L.decoder (L.sound cov)
      step := walk, perm := perm, gap := gap, d := d, ds := ds
      size := sz
      queries := nq.trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
      seeds := seeds (p:=p) P D.random
      q := q, pr := lo, limit := hi, digits := digits bin }
  let chips (e : M.E) (s : P.I × D.R) :=
    (wires (M.game.left e) (⟨e,rfl⟩,s.1) s.2).some
  let B : Check r (Chip.Layout l D.J P.J d) P.J :=
    { net := fun e s => (chips e s).extend
      yes := none, sym := Chip.out, digit := Chip.field, common := P.net.bits
      sound := fun e s z hz => (chips e s).project (q:=q) hz
      complete := fun e s row t h => (chips e s).supply (q:=q) (row:=row) (s:=t) h }
  have hd : d+1 ≤ u^8 := (show d+1 ≤ u^4 by omega).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  let data : SmallCheck r :=
    { I := Chip.Layout l D.J P.J d, C := P.J, localCheck := B
      tape := Chip.count ht ok.1 small nq hd P
      symbol := P.pins.trans (Nat.pow_le_pow_right (by omega) (by have := ok.1; omega)) }
  exact ⟨r,next r hu,⟨again data hu ok.1 hl⟩⟩

#print axioms step
end
end FlowShop.Game.Projection.Bundle.Apply

