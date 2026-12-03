import Historical329Data
open MoserWorm WormCoverage MoserWorm.LowerBound.Certificate
namespace FifthStrict.Historical329
def raw : Box := [(0, 75458536021636699), (169781706048682566, 226375608064910089), (0, 113187804032455044), (0, 43515148693940453), (0, 34443529950129554), (-43515148693940453, 0), (-34443529950129554, 0), (-43515148693940453, 0), (-34443529950129554, 0)]
theorem address : (Partition.partGroups[10]?.bind fun row => row.cuts[9]?) = some raw := by decide +kernel
theorem raw_mem (p : Placement) (hm : inBox nativeReal (nativeCoord p) 0 raw) :
    root.Mem (placementCoordinates p) := by
  have scale (m : Int) : DIval.val m = nativeReal m := by
    norm_num [nativeReal,nativeScale,DIval.val,dfxS]
  intro i
  fin_cases i
  · apply DIval.mem_iff_val.mpr
    simp only [scale]
    exact ⟨hm.1, hm.2.1⟩
  · apply DIval.mem_iff_val.mpr
    simp only [scale]
    exact ⟨hm.2.2.1, hm.2.2.2.1⟩
  · apply DIval.mem_iff_val.mpr
    simp only [scale]
    exact ⟨hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩
  · apply DIval.mem_iff_val.mpr
    simp only [scale]
    exact ⟨hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1⟩
  · apply DIval.mem_iff_val.mpr
    simp only [scale]
    exact ⟨hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1⟩
  · apply DIval.mem_iff_val.mpr
    simp only [scale]
    exact ⟨hm.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · apply DIval.mem_iff_val.mpr
    simp only [scale]
    exact ⟨hm.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · apply DIval.mem_iff_val.mpr
    simp only [scale]
    exact ⟨hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · apply DIval.mem_iff_val.mpr
    simp only [scale]
    exact ⟨hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
#print axioms address
#print axioms raw_mem
end FifthStrict.Historical329
