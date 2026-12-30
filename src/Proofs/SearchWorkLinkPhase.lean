import SearchWorkLinkPlans
namespace SharpFlow.Advice.Eliminate.Sampling.Flexible.Work.Link
set_option maxHeartbeats 550000
set_option maxRecDepth 3200


variable (G : Feed) {Z : ℕ}

def taskAt (F : Formula) (a n : ℕ) (t : List Bits) : Job := fun k =>
  let q := F.q a n k
  let r := G.row q
  let c := G.decision q
  let u := t[r.1]?.getD []
  let ps := pins F a n k u
  (c.1.rename (wire (fun _ => .lit false) Port.lit ps),r.2+c.2)

/-- List all slots once, including zero widths. Use the same rows for
    the cartesian product and the sum of the individual charges. -/
def request (F : Formula) (a n : ℕ) : Paid (List Job) × ℕ :=
  let s := G.slots (F.q a n 0)
  let widths := (List.range s.1).map G.width
  let z := cart (widths.map Prod.fst)
  (⟨z.out.map (taskAt G F a n),z.visits + 1 + 2*s.1 + z.out.length⟩,
    s.2 + (widths.map Prod.snd).sum)

theorem request_eq (F : Formula) (a n : ℕ) :
    let d := request G F a n
    d.1.out.map strip = (prepare G.runner F a n).out ∧
    d.1.visits = (prepare G.runner F a n).visits := by
  simp only [request,prepare,List.map_map]
  exact ⟨rfl,rfl⟩

theorem request_cost (F : Formula) (a n : ℕ) (M : ℕ)
    (slot : (G.slots (F.q a n 0)).2 ≤ M)
    (width : ∀ i < (G.slots (F.q a n 0)).1, (G.width i).2 ≤ M)
    (jobs : ∀ k, (G.row (F.q a n k)).2 + (G.decision (F.q a n k)).2 ≤ M) :
    let d := request G F a n
    d.2 ≤ (prepare G.runner F a n).visits*M ∧
    ∀ p ∈ d.1.out, within M p := by
  intro d
  let s := G.slots (F.q a n 0)
  let xs := ((List.range s.1).map G.width).map Prod.snd
  have sm : xs.sum ≤ s.1*M := by
    have bound : ∀ y ∈ xs, y ≤ M := by
      intro y hy
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
      exact width i (List.mem_range.mp hi)
    simpa only [xs,List.length_map,List.length_range,smul_eq_mul] using
      List.sum_le_card_nsmul xs _ bound
  constructor
  · rw [← (request_eq G F a n).2]
    apply le_trans (Nat.add_le_add slot sm)
    rw [Nat.add_comm M,←Nat.succ_mul s.1 M]
    apply Nat.mul_le_mul_right
    dsimp only [d,request,s]
    omega
  · intro p hp
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
    exact jobs

def round (v : Net Port) (a b : ℕ) (outer : Bool) : Round × ℕ :=
  let F := encode v b
  let n := b + v.size
  let test := F.check
  let ps := request G F a n
  let body := generate test n ps.1.out
  let values := if outer then find test n ps.1.out else (⟨none,0⟩,0)
  let base := 4 + 2 * walk v + F.code.length + checks F.eqs
  (⟨body.1.out,values.1.out,base + ps.1.visits + body.1.visits + values.1.visits +
    F.q a n 0 + walk body.1.out + 1⟩,ps.2+body.2+values.2)

theorem round_ok (v : Net Port) (a b : ℕ) (outer : Bool)
    (covered : phaseCovered G.runner G.charges Z v a b) :
    let u := round G v a b outer
    let w := runPhase G.runner v a b outer
    u.1 = w ∧ u.2 ≤ w.visits * reserve G.charges Z := by
  let F := encode v b
  let n := b + v.size
  let M := reserve G.charges Z
  obtain ⟨slot,width,jobs⟩ := covered
  obtain ⟨small,good⟩ := request_cost G F a n M slot width jobs
  obtain ⟨ed,ev⟩ := request_eq G F a n
  obtain ⟨eb,cb⟩ := generate_ok F.check n _ good
  rw [ed] at eb cb
  have pick :
      let y := if outer then find F.check n (request G F a n).1.out else (⟨none,0⟩,0)
      let z := if outer then extract F.check n (prepare G.runner F a n).out else ⟨none,0⟩
      y.1 = z ∧ y.2 ≤ z.visits*M := by
    cases outer with
    | false => exact ⟨rfl,Nat.zero_le _⟩
    | true =>
      have h := find_ok F.check n _ good
      rw [ed] at h
      exact h
  obtain ⟨ef,cf⟩ := pick
  dsimp only [round,runPhase,phase]
  dsimp only [F,n] at eb ev ef cb cf small
  rw [eb,ef,ev]
  refine ⟨rfl, (add (add small cb) cf).trans (Nat.mul_le_mul_right M ?_)⟩
  omega

end SharpFlow.Advice.Eliminate.Sampling.Flexible.Work.Link
