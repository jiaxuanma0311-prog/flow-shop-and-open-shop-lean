import PathWorkCode
namespace PathWork
open FlowShop.CurrentPaths Joint Joint.Family Joint.Forest Joint.Preorder Joint.Preorder.Meter
open Seed Seed.Existence SharpFlow.Advice.Eliminate.Traversal
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open Joint.Kernel
noncomputable section

variable {A U V C R : Type} {T d : ℕ}

def play (port : U → V → U) (row : ℕ → A × V) (u : U) (a : ℕ) :
    Book A C U T → C → List ℕ
  | [], _ => []
  | x::xs, c =>
    let s := row (a+xs.length)
    (if x.active c then x.output (port u s.2) else []) ++ play port row u a xs (x.gate.next c s.1)

variable (port : U → V → U) (row : ℕ → A × V) (u : U)

theorem play_eq (xs : Book A C U T) (c : C) (g : ℕ → Cell A C U T)
    (same : ∀ i < xs.length, g i = annotate xs i) :
    play port row u 0 xs c = raw g port row u xs.length c := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    have e : g xs.length = x := by rw [same _ (by simp)]; simp [annotate]
    have rest (i) (h : i < xs.length) : g i = annotate xs i := by
      rw [same i (by simp; omega),annotate,if_neg h.ne]
    simp only [play,zero_add,List.length_cons,raw,e,ih _ rest]

theorem play_suffix (on : Mode → Bool) (xs : Book A C U T)
    (ys : Book A (Mode × C) U T) (a : ℕ) (m : Mode) (z : List ℕ)
    (hz : ∀ c, play port row u a ys (m,c) = z) (c : C) :
    play port row u a (xs.map (guarded on) ++ ys) (m,c) =
    (if on m then play port row u (a+ys.length) xs c else []) ++ z := by
  induction xs generalizing c with
  | nil => simp [play,hz]
  | cons x xs ih =>
    cases eq : on m <;>
      simp [play,guarded,lift,ih,eq,List.append_assoc,Nat.add_assoc,Nat.add_comm xs.length ys.length]

theorem play_fork (coin : A → Mode) (xs ys : Book A C U T)
    (a : ℕ) (c : Mode × C) (l r : List ℕ)
    (hl : ∀ x, play port row u (a+ys.length) xs x = l)
    (hr : ∀ x, play port row u a ys x = r) :
    play port row u a (branch coin xs ys) c =
      (if (coin (row (a+xs.length+ys.length)).1).1 then l else []) ++
      (if (coin (row (a+xs.length+ys.length)).1).2 then r else []) := by
  have right (m : Mode) (x : C) :
      play port row u a (ys.map (guarded Prod.snd)) (m,x) = if m.2 then r else [] := by
    simpa [hr] using play_suffix port row u Prod.snd ys [] a m [] (fun _ => rfl) x
  simp only [branch,play,List.length_append,List.length_map,selectGate,Bool.false_eq_true,
    if_false,List.nil_append,play_suffix port row u Prod.fst _ _ _ _ _ (right _),hl,Nat.add_assoc]

theorem play_call (g : Source U T) (s : ℝ) (f : U → List ℕ) (a : ℕ) (c : C) :
    play port row u a (terminal g s f d) c =
      f (port u (row (a+(width d-1))).2) := by
  have emp (n : ℕ) : play port row u a (List.replicate n (blank (T:=T))) c = [] := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,play]; exact ih
  simp [terminal,play,Source.gate,emp]

variable {cfg : Config} {s F v : ℝ} {D T l m r P n : ℕ}
    [Fintype A] [Nonempty A] [Fintype U] [Nonempty U]
    {port : U → V → U} {table : R → ℕ → A × V}

def Realizes (D T : ℕ) (F : ℝ) (l r : ℕ) (tr : Tree cfg Word s)
    (out : U → List ℕ) : Prop :=
  (∀ u, Interval l r (out u)) ∧ (draw U).E (fun u => ((out u).length:ℝ)) ≤ s*F ∧
  ∀ H : Finset (ℕ × ℕ), ∃ p : K T, Implements (Forest.step D T H) tr p ∧
    ∀ t (f : Clock T → ℝ), (draw U).E (fun u => f (Greedy.run H (out u) t)) = (p t).E f

def Plays (D T : ℕ) (F : ℝ) (d l r : ℕ) (tr : Tree cfg Word s)
    (port : U → V → U) (table : R → ℕ → A × V) (out : R → U → ℕ → List ℕ) : Prop :=
  ∀ H : Finset (ℕ × ℕ), ∃ (p : K T) (xs : Book A (Stack d) U T),
    Implements (Forest.step D T H) tr p ∧ Verified xs d p s F ∧ tracksAll H xs ∧
      Layout l r xs ∧ ∀ w u a c, play port (table w) u a xs c = out w u a

theorem Realizes.place {tr : Tree cfg Word s} {out : U → List ℕ}
    (ok : Realizes D T F l r tr out) (lr : l ≤ r) :
    Plays D T F d l r tr port table
      (fun w u a => out (port u (table w (a+(width d-1))).2)) := by
  obtain ⟨range,len,clock⟩ := ok
  rw [drawE] at len
  intro H
  obtain ⟨p,h,e⟩ := clock H
  have checked := checked_call (A:=A) (C:=Stack d) (source H T out) out d tr.positive.le len
  refine ⟨p,terminal (source H T out) s out d,h,?_,terminal_tracks _ _ _ _,
    Layout.call _ _ _ _ lr range,fun _ _ _ _ => play_call _ _ _ _ _ _ _ _⟩
  exact ⟨checked.len,fun f c t => (checked.law f c t).trans (by
    rw [Source.law,Law.mapE]; exact e t f),checked.mass,checked.all,checked.pos⟩

variable {coin : A → Mode} {L : Tree cfg Word v} {B : Tree cfg Word s}
    {f g : R → U → ℕ → List ℕ}

def forkOut (coin : A → Mode) (table : R → ℕ → A × V) (d : ℕ)
    (f g : R → U → ℕ → List ℕ) (w : R) (u : U) (a : ℕ) :=
  let k := coin (table w (a+width d+width d)).1
  (if k.1 then f w u (a+width d) else []) ++ (if k.2 then g w u a else [])

omit [Fintype A] [Nonempty A] [Fintype U] [Nonempty U] in
theorem branch_play (xs ys : Book A (Stack d) U T) (w : R) (u : U)
    (a : ℕ) (c : Stack (d+1)) (lx : xs.length = width d) (ly : ys.length = width d)
    (hl : ∀ a c, play port (table w) u a xs c = f w u a)
    (hr : ∀ a c, play port (table w) u a ys c = g w u a) :
    play port (table w) u a (branch coin xs ys) c = forkOut coin table d f g w u a := by
  rw [play_fork _ _ _ _ _ _ _ _ _ _ (hl _) (hr _),lx,ly]
  rfl

theorem Plays.combine (coins : Coins cfg coin) (eq : (1+2*cfg.β)*v = s)
    (hl : Plays D T F d l m L port table f) (hr : Plays D T F d m r B port table g) :
    Plays D T F (d+1) l r (.node eq false L B) port table (forkOut coin table d f g) := by
  intro H
  obtain ⟨i,x,hx,vx,tx,lx,ex⟩ := hl H
  obtain ⟨j,y,hy,vy,ty,ly,ey⟩ := hr H
  exact ⟨_,branch coin x y,.plain eq hx hy,checked_fork coins eq vx vy,
    branch_tracks H coin tx ty,Layout.fork coin lx ly,
    fun w u a c => branch_play x y w u a c vx.len vy.len (ex w u) (ey w u)⟩

variable [Fintype V] [Nonempty V] [Fintype R] [Nonempty R]
theorem Plays.close (coins : Coins cfg coin) (eq : (1+2*cfg.β)*v = s)
    (hp : 2 ≤ P) (w : width (d+1) < 2*P) (sz : 4^(d+1) ≤ P^4)
    (η : 1/(P:ℝ)^100 ≤ cfg.η)
    (perm : ∀ z, Function.Bijective (fun u => port u z))
    (mix : mixes port (1/(P:ℝ)^300))
    (rows : good table (width (d+1)) (P^500) (1/(P:ℝ)^110))
    (hl : Plays D T (inflation P (d+1) n) d l m L port table f)
    (hr : Plays D T (inflation P (d+1) n) d m r B port table g) :
    Realizes D T (inflation P (d+1) (n+1)) l r (.node eq true L B)
      (fun z : U × R => forkOut coin table d f g z.2 z.1 0) := by
  let out := fun z : U × R => forkOut coin table d f g z.2 z.1 0
  have joint (H : Finset (ℕ × ℕ)) :
      (∀ z, Interval l r (out z)) ∧
      (draw (U × R)).E (fun z => ((out z).length:ℝ)) ≤ s*inflation P (d+1) (n+1) ∧
      ∃ k : K T, Implements (Forest.step D T H) (.node eq true L B) k ∧
        ∀ t (f : Clock T → ℝ), (draw (U × R)).E (fun z => f (Greedy.run H (out z) t)) = (k t).E f := by
    obtain ⟨i,x,hx,vx,tx,lx,ex⟩ := hl H
    obtain ⟨j,y,hy,vy,ty,ly,ey⟩ := hr H
    let xs : Book A (Stack (d+1)) U T := branch coin x y
    have e : out = fun z : U × R => raw (annotate xs) port (table z.2) z.1 xs.length (initial (d+1)) :=
      funext fun z => (branch_play (coin:=coin) (f:=f) (g:=g) x y z.2 z.1 0 (initial (d+1))
        vx.len vy.len (ex z.2 z.1) (ey z.2 z.1)).symm.trans
          (play_eq _ _ _ xs _ _ (fun _ _ => rfl))
    rw [e]
    exact ⟨fun z => (Layout.fork coin lx ly).scan port (table z.2) z.1 _,
      stitch_raw (h:=n) H hp w sz η port perm mix table rows eq hx hy xs (initial (d+1))
        (checked_fork coins eq vx vy) (branch_tracks H coin tx ty)⟩
  exact ⟨(joint ∅).1,(joint ∅).2.1,fun H => (joint H).2.2⟩

end
end PathWork
