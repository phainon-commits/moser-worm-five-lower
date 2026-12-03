import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3Exception09
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(56593902016227524,66026219018932111),(219301370312881648,226375608064910089),(0,28296951008113761),(10878787173485113,21757574346970226),(-12916323731298583,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-17221764975064777,0)]

def boxWholeL : Box := [(56593902016227524,66026219018932111),(219301370312881648,226375608064910089),(0,28296951008113761),(10878787173485113,21757574346970226),(-12916323731298583,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,0)]

def ruleWholeL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 2, 3, 1, 5, 6, 0]⟩,(.cut 2 5 true (.side 3 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryWholeL : EfficientHigh.check ruleWholeL boxWholeL = true := by decide +kernel

theorem areaWholeL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeL boxWholeL).symm.trans geometryWholeL) hit

def boxWholeR : Box := [(56593902016227524,66026219018932111),(219301370312881648,226375608064910089),(0,28296951008113761),(10878787173485113,21757574346970226),(-12916323731298583,-8610882487532389),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,0)]

def ruleWholeR : FullHigh.Rule := .corner [⟨⟨32902562955870208,[2, 1, 5, 6, 0]⟩,.terminal⟩,⟨⟨20457245882702336,[2, 1, 6, 0]⟩,.terminal⟩,⟨⟨18697785199355392,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryWholeR : EfficientHigh.check ruleWholeR boxWholeR = true := by decide +kernel

theorem areaWholeR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeR boxWholeR).symm.trans geometryWholeR) hit

theorem areaWhole (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWhole) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWhole 6 hit with left | right
  · exact areaWholeL p w left
  · exact areaWholeR p w right

theorem source_Whole : native3View.lookup (321,21,1,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.Native3Exception09
