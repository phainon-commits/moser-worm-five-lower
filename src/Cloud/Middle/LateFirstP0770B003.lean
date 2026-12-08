import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0770B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1357784847336377),(-1359848396685640,0),(0,2152720621883097)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨36018344975330304,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨24029601638575616,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨12009647424022016,[1, 11, 8, 5, 0, 6, 2]⟩,.terminal⟩] .done
def boxR01 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1125089258909697),(-2719696793371279,0),(0,2152720621883097)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨16381200857481472,[1, 11, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨27316872326456064,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨19693917895998720,[1, 11, 3, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨8665602957991680,[1, 11, 5, 0, 6, 2]⟩,.terminal⟩] .done
def boxR02 : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-1348552107812298),(-2719696793371279,0),(0,2152720621883097)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-8505349097032261,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨15695179753962240,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨37922510183068928,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨18439904100896768,[1, 11, 3, 4, 0, 9, 2]⟩,.terminal⟩] (.branch (0,1) (.branch (2,3) (.branch (2,1) (.branch (1,1) .done .done) .done) .done) .done)
def boxR04 : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-181351670370895),(-2719696793371279,0),(0,2152720621883097)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨30390331584796928,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨17379842415111680,[1, 11, 4, 12, 0, 2]⟩,.terminal⟩,⟨⟨10792895678419968,[1, 11, 3, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨13494524359599360,[0, 2, 1, 11, 8, 5]⟩,.terminal⟩] .done
def boxR05 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨51174920175966208,[2, 1, 11, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨20882673861961728,[1, 8, 5, 0, 9, 6, 2]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((770,4980,2,0),boxR00),((770,4981,2,0),boxR01),((770,4981,4,0),boxR02),((770,4981,7,0),boxR03),((770,4983,3,0),boxR04),((770,5093,4,0),boxR05)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 770 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 770 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (770,4980,2,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (770,4981,2,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (770,4981,4,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (770,4981,7,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (770,4983,3,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (770,5093,4,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
end FifthStrict.CloudMiddle.LateFirstP0770B003
