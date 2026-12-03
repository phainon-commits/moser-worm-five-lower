import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3Exception14
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-19037877553598949,-16318180760227671),(16145404664123228,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxWholeL : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-19037877553598949,-16318180760227671),(16145404664123228,16683584819594002),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxWholeLL : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-19037877553598949,-17678029156913310),(16145404664123228,16683584819594002),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleWholeLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryWholeLL : EfficientHigh.check ruleWholeLL boxWholeLL = true := by decide +kernel

theorem areaWholeLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLL boxWholeLL).symm.trans geometryWholeLL) hit

def boxWholeLR : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-17678029156913310,-16318180760227671),(16145404664123228,16683584819594002),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxWholeLRL : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-17678029156913310,-16998104958570491),(16145404664123228,16683584819594002),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleWholeLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryWholeLRL : EfficientHigh.check ruleWholeLRL boxWholeLRL = true := by decide +kernel

theorem areaWholeLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLRL boxWholeLRL).symm.trans geometryWholeLRL) hit

def boxWholeLRR : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-16998104958570491,-16318180760227671),(16145404664123228,16683584819594002),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxWholeLRRL : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-16998104958570491,-16318180760227671),(16145404664123228,16683584819594002),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxWholeLRRLL : Box := [(0,9432317002704587),(309497901651244261,310382181370247816),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-16998104958570491,-16318180760227671),(16145404664123228,16683584819594002),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleWholeLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryWholeLRRLL : EfficientHigh.check ruleWholeLRRLL boxWholeLRRLL = true := by decide +kernel

theorem areaWholeLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLRRLL boxWholeLRRLL).symm.trans geometryWholeLRRLL) hit

def boxWholeLRRLR : Box := [(0,9432317002704587),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-16998104958570491,-16318180760227671),(16145404664123228,16683584819594002),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxWholeLRRLRL : Box := [(0,9432317002704587),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-16998104958570491,-16658142859399081),(16145404664123228,16683584819594002),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleWholeLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryWholeLRRLRL : EfficientHigh.check ruleWholeLRRLRL boxWholeLRRLRL = true := by decide +kernel

theorem areaWholeLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLRRLRL boxWholeLRRLRL).symm.trans geometryWholeLRRLRL) hit

def boxWholeLRRLRR : Box := [(0,9432317002704587),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-16658142859399081,-16318180760227671),(16145404664123228,16683584819594002),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxWholeLRRLRRL : Box := [(0,9432317002704587),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-16658142859399081,-16318180760227671),(16145404664123228,16683584819594002),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleWholeLRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 5, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryWholeLRRLRRL : EfficientHigh.check ruleWholeLRRLRRL boxWholeLRRLRRL = true := by decide +kernel

theorem areaWholeLRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLRRLRRL boxWholeLRRLRRL).symm.trans geometryWholeLRRLRRL) hit

def boxWholeLRRLRRR : Box := [(0,9432317002704587),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-16658142859399081,-16318180760227671),(16145404664123228,16683584819594002),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleWholeLRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 4, 5]⟩,.terminal⟩] .done

theorem geometryWholeLRRLRRR : EfficientHigh.check ruleWholeLRRLRRR boxWholeLRRLRRR = true := by decide +kernel

theorem areaWholeLRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLRRLRRR boxWholeLRRLRRR).symm.trans geometryWholeLRRLRRR) hit

theorem areaWholeLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLRRLRR 8 hit with left | right
  · exact areaWholeLRRLRRL p w left
  · exact areaWholeLRRLRRR p w right

theorem areaWholeLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLRRLR 5 hit with left | right
  · exact areaWholeLRRLRL p w left
  · exact areaWholeLRRLRR p w right

theorem areaWholeLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLRRL 1 hit with left | right
  · exact areaWholeLRRLL p w left
  · exact areaWholeLRRLR p w right

def boxWholeLRRR : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-16998104958570491,-16318180760227671),(16145404664123228,16683584819594002),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleWholeLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 4, 5, 6]⟩,.terminal⟩] .done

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

def boxWholeR : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-19037877553598949,-16318180760227671),(16683584819594002,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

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

theorem source_Whole : native3View.lookup (527,646,8,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.Native3Exception14
