import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0031B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-8145625337803938,-5439393586742557),(5632989283492376,7574465142117945),(-2719696793371279,0),(11301783264886259,11839963420357033),(0,2719696793371278),(0,2747684323183580)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4664368046004457,8610882487532388),(-5439393586742557,-2719696793371279),(11301783264886259,11839963420357033),(0,2719696793371278),(0,3143630714358829)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,13307737699808846),(0,5439393586742556),(4305441243766194,7705761284214453)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((31,77,0,0),boxR00),((31,77,1,0),boxR01),((31,106,2,0),boxR02)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 31 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 31 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (31,77,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (31,77,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (31,106,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
end FifthStrict.CloudMiddle.LateFirstP0031B000
