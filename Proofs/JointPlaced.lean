import JointLeaves
namespace FlowShop.CurrentPaths.Joint.Forest
open Seed Finset Kernel Preorder Preorder.Meter
noncomputable section
variable {cfg : Config} {s F a : ℝ} {U V A : Type} {l m r T D d : ℕ}
variable [Fintype A] [Nonempty A] [Fintype U] [Nonempty U]

def Placed (A U : Type) [Fintype A] [Nonempty A] [Fintype U] [Nonempty U]
    (D T : ℕ) (F : ℝ) (d l r : ℕ) (tr : Tree cfg Word s) : Prop :=
  ∃ dark : Book A (Stack d) U 0, ∀ H : Finset (ℕ × ℕ),
    ∃ (p : K T) (xs : Book A (Stack d) U T),
      Implements (step D T H) tr p ∧ Verified xs d p s F ∧
      tracksAll H xs ∧ Layout l r xs ∧ xs.map erase = dark

theorem Built.place {tr : Tree cfg Word s} (b : Built D T U F l r tr) (lr : l ≤ r) :
    Placed A U D T F d l r tr := by
  obtain ⟨out,range,len,clock⟩ := b
  rw [drawE] at len
  refine ⟨(terminal (source ∅ T out) s out d).map erase,?_⟩
  intro H
  obtain ⟨p,h,e⟩ := clock H
  have checked := checked_call (A:=A) (C:=Stack d) (source H T out) out d tr.positive.le len
  refine ⟨p,terminal (source H T out) s out d,h,?_,terminal_tracks _ _ _ _,Layout.call _ _ _ _ lr range,
    erase_call H ∅ out d s⟩
  exact ⟨checked.len,fun f c t => (checked.law f c t).trans (by
    rw [Source.law,Law.mapE]
    exact e t f),checked.mass,checked.all,checked.pos⟩

variable {coin : A → Mode} {L : Tree cfg Word a} {R : Tree cfg Word s}
theorem Placed.combine (coins : Coins cfg coin) (eq : (1+2*cfg.β)*a = s)
    (hl : Placed A U D T F d l m L) (hr : Placed A U D T F d m r R) :
    Placed A U D T F (d+1) l r (.node eq false L R) := by
  obtain ⟨p,hp⟩ := hl
  obtain ⟨q,hq⟩ := hr
  refine ⟨branch coin p q,?_⟩
  intro H
  obtain ⟨i,x,hx,vx,tx,lx,ex⟩ := hp H
  obtain ⟨j,y,hy,vy,ty,ly,ey⟩ := hq H
  refine ⟨_,branch coin x y,.plain eq hx hy,checked_fork coins eq vx vy,
    branch_tracks H coin tx ty,Layout.fork coin lx ly,?_⟩
  exact (erase_branch coin x y).trans (by rw [ex,ey])

def initial : (d : ℕ) → Stack d
  | 0 => ()
  | d+1 => ((false,false),initial d)

omit [Fintype A] [Nonempty A] [Fintype U] [Nonempty U] in
theorem code_raw (xs : Book A (Stack d) U T) (port : U → V → U)
    (row : ℕ → A × V) (u : U) (dark : Book A (Stack d) U 0)
    (h : xs.map erase = dark) :
    raw (annotate dark) port row u dark.length (initial d) =
    raw (annotate xs) port row u xs.length (initial d) := by
  subst dark
  rw [List.length_map,erase_raw]

variable {W : Type} [Fintype V] [Nonempty V] [Fintype W] [Nonempty W] {P n : ℕ}
def inflation (P d n : ℕ) : ℝ := (1+width d*(1/(P:ℝ)^110))^n

theorem Placed.close (coins : Coins cfg coin) (eq : (1+2*cfg.β)*a = s)
    (hp : 2 ≤ P) (w : width (d+1) < 2*P) (sz : 4^(d+1) ≤ P^4)
    (η : 1/(P:ℝ)^100 ≤ cfg.η)
    (port : U → V → U) (perm : ∀ v, Function.Bijective (fun u => port u v))
    (mix : mixes port (1/(P:ℝ)^300)) (table : W → ℕ → A × V)
    (rows : good table (width (d+1)) (P^500) (1/(P:ℝ)^110))
    (hl : Placed A U D T (inflation P (d+1) n) d l m L)
    (hr : Placed A U D T (inflation P (d+1) n) d m r R) :
    Built D T (U × W) (inflation P (d+1) (n+1)) l r (.node eq true L R) := by
  obtain ⟨p,hp'⟩ := hl
  obtain ⟨q,hq⟩ := hr
  let dark := branch coin p q
  let out := fun z : U × W => raw (annotate dark) port (table z.2) z.1 dark.length (initial (d+1))
  have joint (H : Finset (ℕ × ℕ)) :
      (∀ z, Interval l r (out z)) ∧
      (draw (U × W)).E (fun u => ((out u).length:ℝ)) ≤ s*inflation P (d+1) (n+1) ∧
      ∃ k : K T, Implements (step D T H) (.node eq true L R) k ∧
        ∀ t (f : Clock T → ℝ), (draw (U × W)).E (fun u => f (Greedy.run H (out u) t)) = (k t).E f := by
    obtain ⟨i,x,hx,vx,tx,lx,ex⟩ := hp' H
    obtain ⟨j,y,hy,vy,ty,ly,ey⟩ := hq H
    let xs : Book A (Stack (d+1)) U T := branch coin x y
    have erased : xs.map erase = dark := (erase_branch coin x y).trans (by rw [ex,ey])
    have e : out = fun z : U × W => raw (annotate xs) port (table z.2) z.1 xs.length (initial (d+1)) :=
      funext fun z => code_raw xs port (table z.2) z.1 dark erased
    rw [e]
    exact ⟨fun z => (Layout.fork coin lx ly).scan port (table z.2) z.1 _,
      stitch_raw (h:=n) H hp w sz η port perm mix table rows eq hx hy xs (initial (d+1))
        (checked_fork coins eq vx vy) (branch_tracks H coin tx ty)⟩
  exact ⟨out,(joint ∅).1,(joint ∅).2.1,fun H => (joint H).2.2⟩
end
end FlowShop.CurrentPaths.Joint.Forest
