import GamePolySparse
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots Incidence
namespace Sparse
variable {L : Class} {m : Native L} {A B : Type}

theorem pref (x y : W) : (W.pair x y).fst = x := rfl
theorem suff (x y : W) : (W.pair x y).snd = y := rfl

def warp (f : W → W) (s : W) :=
  nets
    (seq ((band s).list.map fun t => tri (f t.fst) (f t.snd.fst) (f t.snd.snd)))
    (seq ((inv s).list.map fun t => W.pair (f t.fst) (f t.snd)))
    (seq ((copy s).list.map fun t => W.pair (f t.fst) (f t.snd)))
    (seq ((one s).list.map f)) (seq ((zero s).list.map f))

theorem warp_poly {f a : W → W} (s : m.poly a) (h : m.poly f) :
    m.poly (fun w => warp (fun x => f (.pair w x)) (a w)) := by
  have u := m.left m.identity
  have v := m.right m.identity
  have x := m.compose (m.pair u (m.left v)) h
  have y := m.compose (m.pair u (m.right v)) h
  have t := m.pair (m.compose (m.pair u (m.left (m.right v))) h)
    (m.compose (m.pair u (m.right (m.right v))) h)
  have b := m.right s
  have c := m.right b
  have d := m.right c
  exact m.pair (m.map (m.left s) (m.pair x t))
    (m.pair (m.map (m.left b) (m.pair x y))
      (m.pair (m.map (m.left c) (m.pair x y))
        (m.pair (m.map (m.left d) h) (m.map (m.right d) h))))

theorem warp_ok {g : FlowShop.Game.Projection.Net A} {e : A → W} {s : W} (h : Lists g e s)
    {f : W → W} {b : A → W} (eq : ∀ x, f (e x) = b x) : Lists g b (warp f s) := by
  constructor <;> intro t
  · simp only [warp,nets,band,pref,list_seq,List.mem_map,h.band,tri]
    constructor
    · rintro ⟨_,⟨x,y,z,v,rfl⟩,rfl⟩
      exact ⟨x,y,z,v,by simp only [pref,suff,eq]⟩
    · rintro ⟨x,y,z,v,rfl⟩
      exact ⟨_,⟨x,y,z,v,rfl⟩,by simp only [pref,suff,eq]⟩
  · simp only [warp,nets,inv,pref,suff,list_seq,List.mem_map,h.inv]
    constructor
    · rintro ⟨_,⟨x,y,v,rfl⟩,rfl⟩
      exact ⟨x,y,v,by simp only [pref,suff,eq]⟩
    · rintro ⟨x,y,v,rfl⟩
      exact ⟨_,⟨x,y,v,rfl⟩,by simp only [pref,suff,eq]⟩
  · simp only [warp,nets,copy,pref,suff,list_seq,List.mem_map,h.copy]
    constructor
    · rintro ⟨_,⟨x,y,v,rfl⟩,rfl⟩
      exact ⟨x,y,v,by simp only [pref,suff,eq]⟩
    · rintro ⟨x,y,v,rfl⟩
      exact ⟨_,⟨x,y,v,rfl⟩,by simp only [pref,suff,eq]⟩
  · simp only [warp,nets,one,pref,suff,list_seq,List.mem_map,h.one]
    constructor
    · rintro ⟨_,⟨x,v,rfl⟩,rfl⟩
      exact ⟨x,v,eq x⟩
    · rintro ⟨x,v,rfl⟩
      exact ⟨_,⟨x,v,rfl⟩,eq x⟩
  · simp only [warp,nets,zero,pref,suff,list_seq,List.mem_map,h.zero]
    constructor
    · rintro ⟨_,⟨x,v,rfl⟩,rfl⟩
      exact ⟨x,v,eq x⟩
    · rintro ⟨x,v,rfl⟩
      exact ⟨_,⟨x,v,rfl⟩,eq x⟩

end Sparse

end SharpFlow.Advice.Eliminate.GamePoly
