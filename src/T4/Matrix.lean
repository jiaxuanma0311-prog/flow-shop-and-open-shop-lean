import T4.PadSchedule
import T4.SoundBase

namespace FinalT4

variable {C V : Type} [Catalog C] [DecidableEq C] [DecidableEq V]

def raw (g : Formula C V) (m : M g) (j : J g) : Nat :=
  ((edges g m.val).lookup j.val).getD 0

end FinalT4
