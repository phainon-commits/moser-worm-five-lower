import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3Exception17
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(16145404664123228,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxWholeL : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(16145404664123228,16683584819594002),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxWholeLL : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-19037877553598949,-17678029156913310),(16145404664123228,16683584819594002),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleWholeLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryWholeLL : EfficientHigh.check ruleWholeLL boxWholeLL = true := by decide +kernel

theorem areaWholeLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLL boxWholeLL).symm.trans geometryWholeLL) hit

def boxWholeLR : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-17678029156913310,-16318180760227671),(16145404664123228,16683584819594002),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxWholeLRL : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-17678029156913310,-16998104958570491),(16145404664123228,16683584819594002),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleWholeLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryWholeLRL : EfficientHigh.check ruleWholeLRL boxWholeLRL = true := by decide +kernel

theorem areaWholeLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLRL boxWholeLRL).symm.trans geometryWholeLRL) hit

def boxWholeLRR : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-16998104958570491,-16318180760227671),(16145404664123228,16683584819594002),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxWholeLRRL : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16998104958570491,-16318180760227671),(16145404664123228,16683584819594002),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleWholeLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 5, 6]⟩,.terminal⟩] .done

theorem geometryWholeLRRL : EfficientHigh.check ruleWholeLRRL boxWholeLRRL = true := by decide +kernel

theorem areaWholeLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLRRL boxWholeLRRL).symm.trans geometryWholeLRRL) hit

def boxWholeLRRR : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-16998104958570491,-16318180760227671),(16145404664123228,16683584819594002),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleWholeLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 1, 11, 5, 6]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryWholeLRRR : EfficientHigh.check ruleWholeLRRR boxWholeLRRR = true := by decide +kernel

theorem areaWholeLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLRRR boxWholeLRRR).symm.trans geometryWholeLRRR) hit

theorem areaWholeLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLRR 4 hit with left | right
  · exact areaWholeLRRL p w left
  · exact areaWholeLRRR p w right

theorem areaWholeLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLR 5 hit with left | right
  · exact areaWholeLRL p w left
  · exact areaWholeLRR p w right

theorem areaWholeL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeL 5 hit with left | right
  · exact areaWholeLL p w left
  · exact areaWholeLR p w right

def boxWholeR : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(16683584819594002,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleWholeR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryWholeR : EfficientHigh.check ruleWholeR boxWholeR = true := by decide +kernel

theorem areaWholeR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeR boxWholeR).symm.trans geometryWholeR) hit

theorem areaWhole (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWhole) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWhole 6 hit with left | right
  · exact areaWholeL p w left
  · exact areaWholeR p w right

theorem source_Whole : native3View.lookup (527,668,5,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.Native3Exception17
