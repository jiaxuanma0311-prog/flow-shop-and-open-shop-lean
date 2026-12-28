import CurrentCostOpenFit
import CurrentCostOpenTheorem
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

namespace Registers

theorem rank_native (x : W) (xs : List W) : rank x xs = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x = y
    · subst y
      simp [rank,List.idxOf_cons]
    · have e : (y == x) = false := Bool.eq_false_iff.mpr (fun a => h (eq_of_beq a).symm)
      simp [rank,List.idxOf_cons,h,e,ih]


/-- The nonempty suffixes, in increasing order of their starting
positions. Producing all of them takes quadratic copying at worst. -/
def suffixes : List W → List W
  | [] => []
  | x::xs => W.pair x (seq xs) :: suffixes xs

theorem distinct_native (xs : List W) : distinctList xs =
    ((suffixes xs).filter (fun y => !(decide (y.fst ∈ y.snd.list)))).map W.fst := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x ∈ xs <;>
      simp [distinctList,h,ih,suffixes,W.fst,W.snd]

theorem suffix_cost (xs : List W) :
    (seq (suffixes xs)).mass ≤ 1+xs.length*((seq xs).mass+1) := by
  induction xs with
  | nil => simp [seq,W.mass,suffixes]
  | cons x xs ih =>
    have mono := Nat.mul_le_mul_left xs.length
      (show (seq xs).mass + 1 ≤ x.mass + (seq xs).mass + 1 + 1 by omega)
    simp only [suffixes,seq,W.mass,List.length_cons,Nat.succ_mul]
    omega

/-- Closure of ordinary polynomial-time functions on explicitly stored
binary words and arrays. All operations are on raw data. No field
refers to the scheduling instance, to a program, or to its time bill. -/
structure Native (D : Class) where
  poly : (W → W) → Prop
  identity : poly (fun x => x)
  const : ∀ c, poly (fun _ => c)
  compose : ∀ {f g}, poly f → poly g → poly (fun w => g (f w))
  accepts : ∀ {L : List Bool → Prop} {f}, poly f →
    (∀ x, (f (bits x)).ok = true ↔ L x) → L ∈ D
  left : ∀ {f}, poly f → poly (fun x => (f x).fst)
  right : ∀ {f}, poly f → poly (fun x => (f x).snd)
  neg : ∀ {f}, poly f → poly (fun x => .bit (!(f x).ok))
  len : ∀ {f}, poly f → poly (fun x => .nat (f x).list.length)
  sum : ∀ {f}, poly f → poly (fun x => .nat (((f x).list.map W.num).sum))
  tabs : ∀ {f}, poly f → ∀ k d : Nat,
    poly (fun x => seq ((List.range (k*(f x).list.length+d)).map W.nat))
  tails : ∀ {f}, poly f → poly (fun x => seq (suffixes (f x).list))
  flatten : ∀ {f}, poly f → poly (fun x => seq ((f x).list.flatMap W.list))
  branch : ∀ {f g h}, poly f → poly g → poly h →
    poly (fun x => if (f x).ok then g x else h x)
  key : ∀ {f g h}, poly f → poly g → poly h →
    poly (fun x => ((f x).list[(g x).num]?).getD (h x))
  map : ∀ {f g}, poly f → poly g →
    poly (fun x => seq ((f x).list.map (fun y => g (.pair x y))))
  keep : ∀ {f g}, poly f → poly g →
    poly (fun x => seq ((f x).list.filter (fun y => (g (.pair x y)).ok)))
  pair : ∀ {f g}, poly f → poly g → poly (fun x => .pair (f x) (g x))
  add : ∀ {f g}, poly f → poly g → poly (fun x => .nat ((f x).num + (g x).num))
  sub : ∀ {f g}, poly f → poly g → poly (fun x => .nat ((f x).num - (g x).num))
  mul : ∀ {f g}, poly f → poly g → poly (fun x => .nat ((f x).num * (g x).num))
  div : ∀ {f g}, poly f → poly g → poly (fun x => .nat ((f x).num / (g x).num))
  mod : ∀ {f g}, poly f → poly g → poly (fun x => .nat ((f x).num % (g x).num))
  eq : ∀ {f g}, poly f → poly g → poly (fun x => .bit (decide (f x = g x)))
  lt : ∀ {f g}, poly f → poly g → poly (fun x => .bit (decide ((f x).num < (g x).num)))
  le : ∀ {f g}, poly f → poly g → poly (fun x => .bit (decide ((f x).num ≤ (g x).num)))
  both : ∀ {f g}, poly f → poly g → poly (fun x => .bit ((f x).ok && (g x).ok))
  either : ∀ {f g}, poly f → poly g → poly (fun x => .bit ((f x).ok || (g x).ok))
  pos : ∀ {f g}, poly f → poly g → poly (fun x => .nat ((g x).list.idxOf (f x)))
  mem : ∀ {f g}, poly f → poly g → poly (fun x => .bit (decide (f x ∈ (g x).list)))
  cat : ∀ {f g}, poly f → poly g → poly (fun x => seq ((f x).list ++ (g x).list))
variable {D : Class} (m : Native D)

theorem Native.dedup {f} (h : m.poly f) :
    m.poly (fun x => seq (distinctList (f x).list)) := by
  have hh := m.tails h
  have last := m.keep hh (m.neg (m.mem (m.left (m.right m.identity))
    (m.right (m.right m.identity))))
  have u := m.map last (m.left (m.right m.identity))
  simp only [list_seq,W.fst,W.snd] at u
  simp only [distinct_native]
  exact u

theorem Native.nested {b : P}
    (h : m.poly (fun w => b.go w.fst.list.length w.snd)) :
    m.poly (fun w => b.go w.fst.fst.list.length (.pair w.fst.snd w.snd)) := by
  have ctx := m.pair (m.left (m.left m.identity))
    (m.pair (m.right (m.left m.identity)) (m.right m.identity))
  exact m.compose ctx h

theorem Native.program (p : P) :
    m.poly (fun w => p.go w.fst.list.length w.snd) := by
  induction p with
  | arg => exact m.right m.identity
  | dim => exact m.len (m.left m.identity)
  | lit k => exact m.const (.nat k)
  | nil => exact m.const .nil
  | flag v => exact m.const (.bit v)
  | rangeN k l => exact m.tabs (m.left m.identity) k l
  | rangeL _ k l h => exact m.tabs h k l
  | l _ h => exact m.left h
  | r _ h => exact m.right h
  | len _ h => exact m.len h
  | sum _ h => exact m.sum h
  | dedup _ h => exact m.dedup h
  | neg _ h => exact m.neg h
  | branch _ _ _ a b c => exact m.branch a b c
  | index _ _ _ a b c => exact m.key a b c
  | pos _ _ a b =>
    simp only [P.go,rank_native]
    exact m.pos a b
  | bind _ _ a b => exact m.compose (m.pair (m.left m.identity) a) b
  | map _ _ a b => exact m.map a (m.nested b)
  | keep _ _ a b => exact m.keep a (m.nested b)
  | flat _ _ a b =>
    have h := m.flatten (m.map a (m.nested b))
    simp only [list_seq,List.flatMap_map,Function.comp_def] at h
    exact h
  | pair _ _ a b => exact m.pair a b
  | add _ _ a b => exact m.add a b
  | sub _ _ a b => exact m.sub a b
  | mul _ _ a b => exact m.mul a b
  | div _ _ a b => exact m.div a b
  | mod _ _ a b => exact m.mod a b
  | eq _ _ a b => exact m.eq a b
  | lt _ _ a b => exact m.lt a b
  | le _ _ a b => exact m.le a b
  | both _ _ a b => exact m.both a b
  | either _ _ a b => exact m.either a b
  | mem _ _ a b => exact m.mem a b
  | cat _ _ a b => exact m.cat a b

theorem Native.simulate (p : Algorithm) : m.poly p.eval := by
  have start := m.pair (m.const .nil) m.identity
  have first := m.compose start (m.program p.header)
  have done := m.compose (m.pair first m.identity) (m.program p.program)
  exact done

def Native.standard : Standard D := ⟨m.poly,m.simulate,m.compose,m.accepts⟩

#print axioms Native.simulate

end Registers
end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
