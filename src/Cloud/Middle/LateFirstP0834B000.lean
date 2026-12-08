import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0834B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,538180155470774)]
def boxR00L : Box := [(63668139768255964,64847179393594037),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,538180155470774)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨30692783810179840,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨41364810227748096,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done
def boxR00R : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,538180155470774)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)
def boxR01 : Box := [(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]
def boxR01L : Box := [(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]
def boxR01LL : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨36519792075425536,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨18910145653256960,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨16627656309245440,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR01LR : Box := [(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done
def boxR01R : Box := [(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(1076360310941548,2152720621883097)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨36519792075425536,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨18910145653256960,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨16627656309245440,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01LL,boxR01LL),(ruleR01LR,boxR01LR),(ruleR01R,boxR01R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((834,121,1,0),boxR00),((834,212,2,0),boxR01)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 834 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 834 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (834,121,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 0 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (834,212,2,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
end FifthStrict.CloudMiddle.LateFirstP0834B000
