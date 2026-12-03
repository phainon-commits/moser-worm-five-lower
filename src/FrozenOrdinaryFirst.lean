import FrozenSingle_18656
import FrozenSingle_47759
import FrozenSingle_42275
import FrozenSingle_14793

open MoserWorm Set Complex WormCoverage FifthStrict
namespace MoserWorm.GlobalStrict.Four.Ordinary

def localRows : List Row :=
  [FrozenSingle_18656.row72, FrozenSingle_18656.row73, FrozenSingle_47759.row20, FrozenSingle_42275.row95, FrozenSingle_14793.row118]

theorem local_semantics (p : Placement) (w : ℂ ≃ᵢ ℂ) (r : Row)
    (hr : r ∈ localRows) (h : holdsSome nativeReal (nativeCoord p) r.cuts) :
    U4 < normArea5 p w := by
  simp only [localRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact FrozenSingle_18656.row72_excludes p w h
  · exact FrozenSingle_18656.row73_excludes p w h
  · exact FrozenSingle_47759.row20_excludes p w h
  · exact FrozenSingle_42275.row95_excludes p w h
  · exact FrozenSingle_14793.row118_excludes p w h

#print axioms local_semantics
end MoserWorm.GlobalStrict.Four.Ordinary
