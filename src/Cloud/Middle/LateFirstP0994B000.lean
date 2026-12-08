import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0994B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,-1536289522166834),(-10878787173485114,0),(0,2152720621883097)]
def boxR00L : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-7534522176590841),(0,10878787173485113),(-8610882487532389,-1536289522166834),(-10878787173485114,0),(0,2152720621883097)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done
def boxR00R : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,-1536289522166834),(-10878787173485114,0),(0,2152720621883097)]
def boxR00RL : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,-1536289522166834),(-10878787173485114,0),(0,1076360310941548)]
def boxR00RLL : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(10878787173485113,21757574346970226),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,-1536289522166834),(-10878787173485114,0),(0,1076360310941548)]
def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done
def boxR00RLR : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(10878787173485113,21757574346970226),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,-1536289522166834),(-10878787173485114,0),(0,1076360310941548)]
def boxR00RLRL : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(10878787173485113,21757574346970226),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,-1536289522166834),(-10878787173485114,-5439393586742557),(0,1076360310941548)]
def ruleR00RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done
def boxR00RLRR : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(10878787173485113,21757574346970226),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,-1536289522166834),(-5439393586742557,0),(0,1076360310941548)]
def boxR00RLRRL : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(10878787173485113,21757574346970226),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,-1536289522166834),(-5439393586742557,0),(0,1076360310941548)]
def boxR00RLRRLL : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(10878787173485113,21757574346970226),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,-1536289522166834),(-5439393586742557,0),(0,1076360310941548)]
def ruleR00RLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 10]⟩,.terminal⟩] .done
def boxR00RLRRLR : Box := [(58951981266903670,61310060517579817),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(10878787173485113,21757574346970226),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,-1536289522166834),(-5439393586742557,0),(0,1076360310941548)]
def ruleR00RLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done
def boxR00RLRRR : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(10878787173485113,21757574346970226),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,-1536289522166834),(-5439393586742557,0),(0,1076360310941548)]
def ruleR00RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done
def boxR00RR : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,-1536289522166834),(-10878787173485114,0),(1076360310941548,2152720621883097)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RLL,boxR00RLL),(ruleR00RLRL,boxR00RLRL),(ruleR00RLRRLL,boxR00RLRRLL),(ruleR00RLRRLR,boxR00RLRRLR),(ruleR00RLRRR,boxR00RLRRR),(ruleR00RR,boxR00RR)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((994,70,1,0),boxR00)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 994 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 994 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit
theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit
theorem geometryR00RLRL : EfficientHigh.check ruleR00RLRL boxR00RLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRL boxR00RLRL).symm.trans geometryR00RLRL) hit
theorem geometryR00RLRRLL : EfficientHigh.check ruleR00RLRRLL boxR00RLRRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRLL boxR00RLRRLL).symm.trans geometryR00RLRRLL) hit
theorem geometryR00RLRRLR : EfficientHigh.check ruleR00RLRRLR boxR00RLRRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRLR boxR00RLRRLR).symm.trans geometryR00RLRRLR) hit
theorem areaR00RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRRL 0 hit with left | right
  · exact areaR00RLRRLL p w left
  · exact areaR00RLRRLR p w right
theorem geometryR00RLRRR : EfficientHigh.check ruleR00RLRRR boxR00RLRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR00RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRR boxR00RLRRR).symm.trans geometryR00RLRRR) hit
theorem areaR00RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRR 0 hit with left | right
  · exact areaR00RLRRL p w left
  · exact areaR00RLRRR p w right
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLR 7 hit with left | right
  · exact areaR00RLRL p w left
  · exact areaR00RLRR p w right
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (994,70,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
end FifthStrict.CloudMiddle.LateFirstP0994B000
