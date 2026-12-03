import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0048B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0),(0,5439393586742556),(-17221764975064777,0)]

def boxR00L : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 11, 4]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 11, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (1,0) (.branch (2,1) (.branch (0,1) .done (.branch (0,0) (.branch (1,1) .done .done) .done)) .done) .done))

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (48,207,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0),(0,5439393586742556),(-17221764975064777,0)]

def boxR01L : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 6, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (48,207,1,0) = some boxR01 := by native_decide
end FifthStrict.CloudMiddle.Native3P0048B000
