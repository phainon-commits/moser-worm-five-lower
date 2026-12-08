import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0266B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(141484755040568805,142369034759572360),(0,7074237752028440),(-22437498545313047,-21757574346970227),(0,1076360310941548),(-19037877553598949,-16318180760227671),(-6475957929648839,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 1, 3]⟩,.terminal⟩] .done
def boxR01 : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-6507253983891392,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2617006435243917)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 1, 11, 3]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-20576857346039190,-16318180760227671),(-6185462062740575,-4552331457642406),(-2719696793371279,0),(0,2036410297618657)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 5, 1, 11, 3]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((266,683,0,0),boxR00),((266,683,4,0),boxR01),((266,683,5,0),boxR02)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 266 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 266 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (266,683,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (266,683,4,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (266,683,5,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
end FifthStrict.CloudMiddle.LateFirstP0266B000
