import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0525B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(-10538825074313705,-10198862975142295),(1530821071355296,3370823264328833),(-13598483966856393,-10878787173485114),(0,538180155470774),(-2719696793371279,0),(-2453393182797338,0)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩] .done
def boxR01 : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(-10878787173485114,-10538825074313705),(2209034352199678,2901968999506009),(-13598483966856393,-10878787173485114),(0,538180155470774),(-2719696793371279,0),(-1297572080606405,0)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩] .done
def boxR02 : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(-10878787173485114,-10198862975142295),(521570159469091,4305441243766194),(-16318180760227671,-13598483966856393),(0,538180155470774),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((525,2120,0,0),boxR00),((525,2120,1,0),boxR01),((525,2120,4,0),boxR02)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 525 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 525 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (525,2120,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (525,2120,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (525,2120,4,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
end FifthStrict.CloudMiddle.LateFirstP0525B002
