import Dec03.Native455a1b9L1R9
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native455a1b9
def original : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
theorem address : (Partition.partGroups[14]?.bind fun row => row.cuts[7]?) = some original := by decide +kernel
theorem location : Historical.follow original [] = bxb1_9 := by decide +kernel
def retained : List (Nat × Box) := []
theorem retained_exact : remaining tgb1_9 bxb1_9 = retained := by decide +kernel
theorem cover (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : inBox nativeReal (nativeCoord p) 0 bxb1_9) : U4 < normArea5 p w ∨ ∃ i z, (i,z)∈retained ∧ inBox nativeReal (nativeCoord p) 0 z := by
  rw [← retained_exact]
  exact NativePartition.cover _ _ _ _ okb1_9 h
#print axioms cover
theorem entire (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : inBox nativeReal (nativeCoord p) 0 bxb1_9) : U4 < normArea5 p w := by
  simpa [retained] using cover p w h
#print axioms entire
end FifthStrict.Native455a1b9
