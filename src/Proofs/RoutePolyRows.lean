import RoutePolyData

namespace SharpFlow.RoutePoly
open Tests.Ports.Numbered
open SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform.Registers
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4200

variable {n P : ℕ} {D : Class} {m : Native D}

namespace Rows

def indices (p : W) := seq ((List.range (p.list.length+1)).map W.nat)
def prime (p : W) := p.list.length+1

def plus (p a b : W) := W.nat ((a.num + b.num) % prime p)
def minus (p a b : W) := W.nat ((a.num + prime p - b.num) % prime p)
def times (p a b : W) := W.nat ((a.num * b.num) % prime p)
def divW (p a b : W) := pick (keepW (indices p) (fun t => decide (times p t b = a))) (.nat 0)

section
variable {p a b : W → W}
theorem prime_poly (hp : m.poly p) : m.poly (fun s => W.nat (prime (p s))) :=
  m.add (m.len hp) (m.const (.nat 1))

theorem indices_poly (hp : m.poly p) : m.poly (fun s => indices (p s)) := by
  simpa only [Nat.one_mul] using m.tabs hp 1 1

theorem plus_poly (hp : m.poly p) (ha : m.poly a) (hb : m.poly b) :
    m.poly (fun s => plus (p s) (a s) (b s)) :=
  m.mod (m.add ha hb) (prime_poly hp)

theorem minus_poly (hp : m.poly p) (ha : m.poly a) (hb : m.poly b) :
    m.poly (fun s => minus (p s) (a s) (b s)) :=
  m.mod (m.sub (m.add ha (prime_poly hp)) hb) (prime_poly hp)

theorem times_poly (hp : m.poly p) (ha : m.poly a) (hb : m.poly b) :
    m.poly (fun s => times (p s) (a s) (b s)) :=
  m.mod (m.mul ha hb) (prime_poly hp)

theorem div_poly (hp : m.poly p) (ha : m.poly a) (hb : m.poly b) :
    m.poly (fun s => divW (p s) (a s) (b s)) :=
  pick_poly (keep_poly (v:=fun s t => decide (times (p s) t (b s) = a s))
    (indices_poly hp) (m.eq (times_poly (m.compose (m.left m.identity) hp) (m.right m.identity)
      (m.compose (m.left m.identity) hb)) (m.compose (m.left m.identity) ha))) (m.const (.nat 0))
end

section
variable {t : ℕ} [Fact (t+1).Prime] {p : W}
def field (a : ZMod (t+1)) := W.nat a.val

omit [Fact (t+1).Prime] in
theorem field_inj : Function.Injective (@field t) :=
  fun a b h => by
    have e := congrArg (fun i : ℕ => (i : ZMod (t+1))) (W.nat.inj h)
    simpa only [ZMod.natCast_zmod_val] using e

omit [Fact (t+1).Prime] in
theorem plus_eq (hp : p.list.length = t) (a b : ZMod (t+1)) :
    plus p (field a) (field b) = field (a+b) := by
  simp only [plus,prime,hp,field,W.num,ZMod.val_add]

omit [Fact (t+1).Prime] in
theorem times_eq (hp : p.list.length = t) (a b : ZMod (t+1)) :
    times p (field a) (field b) = field (a*b) := by
  simp only [times,prime,hp,field,W.num,ZMod.val_mul]

theorem minus_eq (hp : p.list.length = t) (a b : ZMod (t+1)) :
    minus p (field a) (field b) = field (a-b) := by
  let r := a.val + (t+1) - b.val
  have h : (r : ZMod (t+1)) = a-b := by
    rw [show r = a.val + (t+1) - b.val from rfl,
      Nat.cast_sub (by have h := b.val_lt; omega),Nat.cast_add,ZMod.natCast_zmod_val,
      ZMod.natCast_self,add_zero,ZMod.natCast_zmod_val]
  simp only [minus,prime,hp,field,W.num,← h,ZMod.val_natCast]
  rfl

theorem div_eq (hp : p.list.length = t) (a b : ZMod (t+1)) (hb : b ≠ 0) :
    divW p (field a) (field b) = field (a/b) := by
  let xs := (indices p).list.filter (fun t => decide (times p t (field b) = field a))
  have row : field (a/b) ∈ xs := by
    apply List.mem_filter.mpr
    exact ⟨by simp [indices,hp,field,ZMod.val_lt],
      decide_eq_true ((times_eq hp _ _).trans (congrArg field (div_mul_cancel₀ a hb)))⟩
  have unique : ∀ y ∈ xs, y = field (a/b) := by
    intro y hy
    obtain ⟨mem,eq⟩ := List.mem_filter.mp hy
    rw [indices,list_seq,hp] at mem
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    have he : W.nat k = field (k : ZMod (t+1)) :=
      congrArg W.nat (ZMod.val_natCast_of_lt (List.mem_range.mp hk)).symm
    have z := of_decide_eq_true eq
    rw [he,times_eq hp] at z
    rw [he,← (eq_div_iff hb).mpr (field_inj z)]
  change pick (seq xs) (.nat 0) = _
  cases h : xs with
  | nil => simp only [h,List.not_mem_nil] at row
  | cons v vs => exact unique v (by rw [h]; exact List.mem_cons_self)
end
end Rows

namespace Rows
open Elimination

def coord {A : Type} (cs : Layout A) (i : A) := W.nat (cs.addr i)
def axis {A : Type} (cs : Layout A) := codeList (coord cs) cs.coords
def row {A : Type} {t : ℕ} (cs : Layout A) (v : A → ZMod (t+1)) :=
  codeList (fun i => field (v i)) cs.coords

def pivot (addr y : W) := pick (keepW addr (fun i => !(decide (pick y i = W.nat 0)))) (.nat 0)

def adjust (p y k x i : W) :=
  minus p (pick x i) (times p (divW p (pick x k) (pick y k)) (pick y i))

def corrected (p addr y k x : W) := mapW addr (adjust p y k x)

def update (p addr y xs : W) :=
  let k := pivot addr y
  if k = .nil then xs else mapW xs (corrected p addr y k)

section
variable {p addr x i y k xs : W → W}

theorem pivot_poly (ha : m.poly addr) (hy : m.poly y) :
    m.poly (fun s => pivot (addr s) (y s)) :=
  pick_poly (keep_poly (v:=fun s j => !(decide (pick (y s) j = W.nat 0))) ha
    (m.neg (m.eq (pick_poly (m.compose (m.left m.identity) hy) (m.right m.identity))
      (m.const (.nat 0))))) (m.const (.nat 0))

theorem adjust_poly (hp : m.poly p) (hy : m.poly y) (hk : m.poly k)
    (hx : m.poly x) (hi : m.poly i) :
    m.poly (fun s => adjust (p s) (y s) (k s) (x s) (i s)) :=
  minus_poly hp (pick_poly hx hi) (times_poly hp (div_poly hp (pick_poly hx hk)
    (pick_poly hy hk)) (pick_poly hy hi))

theorem corrected_poly (hp : m.poly p) (ha : m.poly addr) (hy : m.poly y) (hk : m.poly k)
    (hx : m.poly x) :
    m.poly (fun s => corrected (p s) (addr s) (y s) (k s) (x s)) :=
  map_poly (v:=fun s => adjust (p s) (y s) (k s) (x s)) ha
    (adjust_poly (m.compose (m.left m.identity) hp) (m.compose (m.left m.identity) hy)
      (m.compose (m.left m.identity) hk) (m.compose (m.left m.identity) hx) (m.right m.identity))

theorem update_poly (hp : m.poly p) (ha : m.poly addr) (hy : m.poly y) (hx : m.poly xs) :
    m.poly (fun s => update (p s) (addr s) (y s) (xs s)) := by
  have hk := pivot_poly ha hy
  have z := map_poly (v:=fun s => corrected (p s) (addr s) (y s) (pivot (addr s) (y s))) hx
    (corrected_poly (m.compose (m.left m.identity) hp) (m.compose (m.left m.identity) ha)
      (m.compose (m.left m.identity) hy) (m.compose (m.left m.identity) hk) (m.right m.identity))
  have h := m.branch (m.eq hk (m.const .nil)) hx z
  simp only [W.ok,decide_eq_true_eq] at h
  exact h
end

section
variable {A : Type} {t : ℕ} [Fact (t+1).Prime] {p : W} {cs : Layout A}

omit [Fact (t+1).Prime] in
theorem read_eq (ok : cs.Correct) (v : A → ZMod (t+1)) (i : A) :
    pick (row cs v) (coord cs i) = field (v i) := by
  simp [row,coord,pick,W.num,List.getElem?_map,ok i]

omit [Fact (t+1).Prime] in
theorem pivot_eq (ok : cs.Correct) (y : A → ZMod (t+1)) :
    pivot (axis cs) (row cs y) =
    ((cs.coords.find? fun i => decide (y i ≠ 0)).map (coord cs)).getD .nil := by
  suffices ∀ l : List A,
      pick (keepW (codeList (coord cs) l) (fun i => !(decide (pick (row cs y) i = W.nat 0))))
        (.nat 0) = ((l.find? fun i => decide (y i ≠ 0)).map (coord cs)).getD .nil from
    this cs.coords
  intro l
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : y i = 0
    · simp only [keepW,codeList_read,List.map_cons,List.filter_cons,read_eq ok,h,ne_eq,
        not_true_eq_false,decide_false,List.find?_cons,field,ZMod.val_zero,
        decide_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      simpa only [keepW,codeList_read,ne_eq] using ih
    · have hn : field (y i) ≠ W.nat 0 := by
        intro e
        exact h (field_inj (show field (y i) = field 0 by simpa [field] using e))
      simp only [keepW,codeList_read,List.map_cons,List.filter_cons,read_eq ok,hn,h,ne_eq,
        List.find?_cons,decide_false,decide_true,Bool.not_false,↓reduceIte]
      rfl

theorem corrected_eq (hp : p.list.length = t) (ok : cs.Correct)
    (y : A → ZMod (t+1)) (k : A) (hk : y k ≠ 0) (x : A → ZMod (t+1)) :
    corrected p (axis cs) (row cs y) (coord cs k) (row cs x) =
    row cs (clear (k,y) x) := by
  rw [corrected,axis,mapW,codeList_read,row]
  unfold codeList
  rw [List.map_map]
  apply congrArg seq
  apply List.map_congr_left
  intro i _
  change adjust p (row cs y) (coord cs k) (row cs x) (coord cs i) = _
  rw [adjust,read_eq ok,read_eq ok,read_eq ok,read_eq ok,div_eq hp _ _ hk,times_eq hp,minus_eq hp]
  rfl
end
end Rows
namespace Rows
open Elimination

/-- One step eliminates the selected pivot simultaneously in every
input equation and in the probe, in reverse order of the equations. -/
def packet (p addr pro rs : W) := W.pair (.pair p addr) (.pair pro rs)
def startRows (s : W) := W.pair s.snd.fst s.snd.snd
def pivotAt (s i xs : W) := pick xs (.nat (s.snd.snd.list.length-i.num))
def step (s i xs : W) := update s.fst.fst s.fst.snd (pivotAt s i xs) xs
def scan (s : W) : ℕ → W
  | 0 => startRows s
  | i+1 => step s (.nat i) (scan s i)
def cleaned (s : W) := (scan s s.snd.snd.list.length).fst

theorem step_poly (m : Native D) :
    m.poly (fun w => step w.fst.fst w.fst.snd w.snd) := by
  have s := m.left (m.left m.identity)
  have i := m.right (m.left m.identity)
  have z := pick_poly (m.right m.identity) (m.sub (m.len (m.right (m.right s))) i)
  exact update_poly (m.left (m.left s)) (m.right (m.left s)) z (m.right m.identity)

theorem map_bound {l : List W} {f : W → W} {k : ℕ} (h : ∀ i, (f i).mass ≤ k) :
    (codeList f l).mass ≤ l.length*(k+1)+1 := by
  induction l with
  | nil => simp [codeList,seq,W.mass]
  | cons x l ih =>
    have hh := h x
    unfold codeList at ih ⊢
    simp only [List.map_cons,seq,W.mass,List.length_cons,Nat.succ_mul]
    omega

theorem adjusted_bound (p y k x i : W) : (adjust p y k x i).mass ≤ p.mass+2 := by
  unfold adjust minus
  rw [W.mass]
  have z := p.len_bound
  exact Nat.add_le_add_right ((Nat.log2_le_self _).trans
    ((Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos _))).trans z)) _

theorem corrected_bound (p addr y k x : W) :
    (corrected p addr y k x).mass ≤ addr.mass*(p.mass+3)+1 :=
  (map_bound (l:=addr.list) (adjusted_bound p y k x)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ addr.len_bound) _)

theorem scan_len (s : W) (i : ℕ) : (scan s i).list.length = s.snd.snd.list.length+1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [scan,step,update]
    split
    · exact ih
    · simpa only [mapW,codeList_read,List.length_map] using ih

theorem scan_mass (s : W) (i : ℕ) :
    (scan s i).mass ≤ (s.mass+3) + (s.mass+1)*(s.mass*(s.mass+3)+2)+1 := by
  induction i with
  | zero =>
    cases s with
    | pair l r =>
      cases r <;> simp only [scan,startRows,W.snd,W.fst,W.mass] <;> omega
    | _ => simp [scan,startRows,W.snd,W.fst,W.mass] <;> omega
  | succ i ih =>
    rw [scan,step,update]
    split
    · exact ih
    · apply le_trans (map_bound (l:=(scan s i).list) (corrected_bound _ _ _ _))
      have a := s.fst.fst_bound.trans s.fst_bound
      have b := s.fst.snd_bound.trans s.fst_bound
      have c := s.snd.snd.len_bound.trans (s.snd.snd_bound.trans s.snd_bound)
      have z := Nat.mul_le_mul (show (scan s i).list.length ≤ s.mass+1 by rw [scan_len]; omega)
        (show s.fst.snd.mass*(s.fst.fst.mass+3)+1+1 ≤ s.mass*(s.mass+3)+2 by
          have f := Nat.mul_le_mul b (Nat.add_le_add_right a 3); omega)
      omega

open SharpFlow.Advice.Eliminate.CheckWork

private theorem small_id : Small (fun i => i) := Small.par.mono (fun _ => by omega)

theorem cleaned_poly (ops : CheckOps m) : m.poly cleaned := by
  refine m.left (ops.loop (n:=fun s => s.snd.snd.list.length) (F:=scan)
    (small_id.add (((small_id.add (Small.const 3)).add
      ((small_id.add (Small.const 1)).mul
        ((small_id.mul (small_id.add (Small.const 3))).add
          (Small.const 2)))).add (Small.const 1)))
    m.identity (m.len (m.right (m.right m.identity)))
    (m.pair (m.left (m.right m.identity)) (m.right (m.right m.identity))) (step_poly m)
    (fun s i _ => rfl) ?_)
  intro s i _
  exact Nat.add_le_add (s.snd.snd.len_bound.trans (s.snd.snd_bound.trans s.snd_bound))
    (scan_mass s i)

section
variable {A : Type} {t : ℕ} [Fact (t+1).Prime] {p : W} {cs : Layout A}
abbrev Vec (A : Type) (t : ℕ) := A → ZMod (t+1)
def states (cs : Layout A) (rows xs : List (Vec A t)) :=
  codeList (fun v => row cs (run (compile cs.coords rows) v)) xs

theorem update_eq (hp : p.list.length = t) (ok : cs.Correct)
    (r : Vec A t) (rs xs : List (Vec A t)) :
    update p (axis cs) (row cs (run (compile cs.coords rs) r)) (states cs rs xs) =
      states cs (r::rs) xs := by
  let y := run (compile cs.coords rs) r
  rw [update,pivot_eq ok]
  unfold states
  rw [Elimination.compile]
  cases h : cs.coords.find? fun i => decide (run (compile cs.coords rs) r i ≠ 0) with
  | none => rfl
  | some k =>
    have nz := List.find?_some h
    have hk : y k ≠ 0 := of_decide_eq_true nz
    simp only [Option.map_some,Option.getD_some,coord,W.nat.injEq,
      reduceCtorEq,↓reduceIte,mapW,codeList_read]
    unfold codeList
    rw [List.map_map]
    apply congrArg seq
    apply List.map_congr_left
    intro x _
    exact corrected_eq hp ok y k hk _

theorem pivotAt_eq (pro r : Vec A t) (pre rs : List (Vec A t)) :
    pivotAt (packet p (axis cs) (row cs pro) (codeList (row cs) (pre++r::rs)))
      (.nat rs.length) (states cs rs (pro::(pre++r::rs))) =
      row cs (run (compile cs.coords rs) r) := by
  simp only [pivotAt,packet,W.snd,W.num,codeList_read,List.length_map,List.length_append,
    List.length_cons,states,pick]
  rw [show pre.length+(rs.length+1)-rs.length = pre.length+1 by omega]
  simp [List.getElem?_map,List.getElem?_append_right]

theorem scan_eq (hp : p.list.length = t) (ok : cs.Correct) (pro : Vec A t)
    (rs pre : List (Vec A t)) :
    scan (packet p (axis cs) (row cs pro) (codeList (row cs) (pre++rs))) rs.length =
      states cs rs (pro::(pre++rs)) := by
  induction rs generalizing pre with
  | nil => rfl
  | cons r rs ih =>
    have z := ih (pre++[r])
    rw [List.append_assoc,List.singleton_append] at z
    rw [List.length_cons,scan,z,step,pivotAt_eq]
    exact update_eq hp ok r rs _

theorem cleaned_eq (hp : p.list.length = t) (ok : cs.Correct) (pro : Vec A t)
    (rs : List (Vec A t)) :
    cleaned (packet p (axis cs) (row cs pro) (codeList (row cs) rs)) =
      row cs (run (compile cs.coords rs) pro) := by
  have h := scan_eq hp ok pro rs []
  rw [List.nil_append] at h
  rw [cleaned,show (packet p (axis cs) (row cs pro) (codeList (row cs) rs)).snd.snd.list.length =
    rs.length by simp [packet,W.snd],h]
  rfl
end
end Rows
end SharpFlow.RoutePoly
