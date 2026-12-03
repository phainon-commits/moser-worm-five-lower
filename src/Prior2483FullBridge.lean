import Prior2483FullTree
open MoserWorm WormCoverage MoserWorm.LowerBound.Certificate FifthStrict
namespace Prior2483FullBridge
def raw : Box := [(66026219018932111,68384298269608258),(341331971535372243,343100530973379353),(0,14148475504056880),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]
theorem raw_mem (p : Placement) (hm : inBox nativeReal (nativeCoord p) 0 raw) :
    Prior2483FullTree.root.Mem (placementCoordinates p) := by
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
theorem strict_five (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : inBox nativeReal (nativeCoord p) 0 raw) : U4 < normArea5 p w := Prior2483FullTree.strict_five p w (raw_mem p h)
#print axioms strict_five
end Prior2483FullBridge
