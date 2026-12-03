import Dec03.Resumed449
import Dec03.Adaptive449ClosedLeaf59
import Dec03.Adaptive449ClosedLeaf63
import Dec03.Adaptive449ClosedLeaf83
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Adaptive449Closed

theorem roots : Resumed449.rest =
    [(59,Adaptive449ClosedLeaf59.bRoot),(63,Adaptive449ClosedLeaf63.bRoot),(83,Adaptive449ClosedLeaf83.bRoot)] := by
  decide +kernel

theorem entire (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (h : Endpoint.NativeInside p Native449a1b84.bxb1_84) : U4 < normArea5 p w := by
  rcases Resumed449.cover p w h with yes | ⟨i,z,hi,hz⟩
  · exact yes
  rw [roots] at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with e | e | e
  · cases e
    exact Adaptive449ClosedLeaf59.area p w hz
  · cases e
    exact Adaptive449ClosedLeaf63.area p w hz
  · cases e
    exact Adaptive449ClosedLeaf83.area p w hz

theorem fromFrozenRoot (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (h : Endpoint.NativeInside p Native449a1b84.original) : U4 < normArea5 p w := by
  apply entire p w
  rw [← Native449a1b84.location]
  exact h

#print axioms entire
#print axioms fromFrozenRoot
end FifthStrict.Adaptive449Closed
