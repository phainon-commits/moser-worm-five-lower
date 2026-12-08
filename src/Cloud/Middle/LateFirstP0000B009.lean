import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0000B009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(74869016208967662,75458536021636699),(35371188760142201,35813328619643978),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-8341792409797002),(-15638256561884852,-14958332363542032),(-13643337297129211,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1172194749284171)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 1, 11, 7, 4]⟩,(.rotate 3 .terminal)⟩] .done
def boxR01 : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13771840486880808),(-13005261537315836,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 10, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done
def boxR02 : Box := [(66026219018932111,75458536021636699),(38908307636156421,42445426512170641),(7074237752028440,14148475504056880),(-20329407965233243,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def boxR02L : Box := [(66026219018932111,75458536021636699),(38908307636156421,42445426512170641),(7074237752028440,14148475504056880),(-20329407965233243,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-13454503886769358),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨24381173761113088,[0, 5, 1, 7]⟩,.terminal⟩,⟨⟨47676420276814848,[0, 5, 6, 1, 7]⟩,.terminal⟩] .done
def boxR02R : Box := [(66026219018932111,75458536021636699),(38908307636156421,42445426512170641),(7074237752028440,14148475504056880),(-20329407965233243,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-9518938776799475),(-13454503886769358,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def boxR02RL : Box := [(66026219018932111,75458536021636699),(38908307636156421,42445426512170641),(7074237752028440,14148475504056880),(-20329407965233243,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-10198862975142295),(-13454503886769358,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def boxR02RLL : Box := [(66026219018932111,75458536021636699),(38908307636156421,42445426512170641),(7074237752028440,14148475504056880),(-20329407965233243,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-10198862975142295),(-13454503886769358,-13185413809033971),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨24381173761113088,[0, 5, 1, 7]⟩,.terminal⟩,⟨⟨47676420276814848,[0, 5, 6, 1, 7]⟩,.terminal⟩] .done
def boxR02RLR : Box := [(66026219018932111,75458536021636699),(38908307636156421,42445426512170641),(7074237752028440,14148475504056880),(-20329407965233243,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-10198862975142295),(-13185413809033971,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def boxR02RLRL : Box := [(66026219018932111,75458536021636699),(38908307636156421,42445426512170641),(7074237752028440,14148475504056880),(-20329407965233243,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-10198862975142295),(-13185413809033971,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def ruleR02RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 7]⟩,.terminal⟩] .done
def boxR02RLRR : Box := [(66026219018932111,75458536021636699),(38908307636156421,42445426512170641),(7074237752028440,14148475504056880),(-20329407965233243,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-10198862975142295),(-13185413809033971,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def ruleR02RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 7, 12, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩] .done
def boxR02RR : Box := [(66026219018932111,75458536021636699),(38908307636156421,42445426512170641),(7074237752028440,14148475504056880),(-20329407965233243,-16318180760227671),(-12916323731298583,-8610882487532389),(-10198862975142295,-9518938776799475),(-13454503886769358,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨24381173761113088,[0, 5, 1, 7]⟩,.terminal⟩,⟨⟨47676420276814848,[0, 5, 6, 1, 7]⟩,.terminal⟩] .done
def boxR03 : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-9518938776799475,-8159090380113836),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]
def boxR03L : Box := [(70742377520284405,73100456770960552),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-9518938776799475,-8159090380113836),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨23490313970465792,[5, 6, 1, 7, 4, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29180998045192960,[0, 5, 6, 1, 7]⟩,.terminal⟩,⟨⟨14742883761648128,[0, 2, 1, 7, 4]⟩,.terminal⟩,⟨⟨4643398260621056,[0, 5, 2, 1, 7]⟩,.terminal⟩] .done
def boxR03R : Box := [(73100456770960552,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-9518938776799475,-8159090380113836),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 1, 11, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02L,boxR02L),(ruleR02RLL,boxR02RLL),(ruleR02RLRL,boxR02RLRL),(ruleR02RLRR,boxR02RLRR),(ruleR02RR,boxR02RR),(ruleR03L,boxR03L),(ruleR03R,boxR03R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((0,11846,0,0),boxR00),((0,11850,2,0),boxR01),((0,11906,1,0),boxR02),((0,11970,4,0),boxR03)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 0 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 0 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (0,11846,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (0,11850,2,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit
theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit
theorem geometryR02RLRL : EfficientHigh.check ruleR02RLRL boxR02RLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRL boxR02RLRL).symm.trans geometryR02RLRL) hit
theorem geometryR02RLRR : EfficientHigh.check ruleR02RLRR boxR02RLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRR boxR02RLRR).symm.trans geometryR02RLRR) hit
theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLR 8 hit with left | right
  · exact areaR02RLRL p w left
  · exact areaR02RLRR p w right
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right
theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (0,11906,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (0,11970,4,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
end FifthStrict.CloudMiddle.LateFirstP0000B009
