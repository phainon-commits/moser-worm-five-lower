import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0926B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(1236115599803336,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777)]
def boxR00L : Box := [(0,2358079250676146),(339563412097365133,353711887601422013),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(1236115599803336,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777)]
def boxR00LL : Box := [(0,2358079250676146),(339563412097365133,353711887601422013),(212227132560853208,213995691998860318),(-21757574346970227,-16318180760227671),(1236115599803336,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 4, 10, 11, 2]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩] .done
def boxR00LR : Box := [(0,2358079250676146),(339563412097365133,353711887601422013),(213995691998860318,215764251436867428),(-21757574346970227,-16318180760227671),(1236115599803336,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777)]
def boxR00LRL : Box := [(0,2358079250676146),(339563412097365133,353711887601422013),(213995691998860318,215764251436867428),(-21757574346970227,-16318180760227671),(1236115599803336,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]
def boxR00LRLL : Box := [(0,2358079250676146),(339563412097365133,353711887601422013),(213995691998860318,215764251436867428),(-21757574346970227,-16318180760227671),(1236115599803336,4923499043667862),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]
def ruleR00LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 9, 8, 4, 5, 11, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR00LRLR : Box := [(0,2358079250676146),(339563412097365133,353711887601422013),(213995691998860318,215764251436867428),(-21757574346970227,-16318180760227671),(4923499043667862,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]
def boxR00LRLRL : Box := [(0,1179039625338073),(339563412097365133,353711887601422013),(213995691998860318,215764251436867428),(-21757574346970227,-16318180760227671),(4923499043667862,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]
def boxR00LRLRLL : Box := [(0,1179039625338073),(339563412097365133,353711887601422013),(213995691998860318,214879971717863873),(-21757574346970227,-16318180760227671),(4923499043667862,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]
def ruleR00LRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 4, 10, 11, 2]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩] .done
def boxR00LRLRLR : Box := [(0,1179039625338073),(339563412097365133,353711887601422013),(214879971717863873,215764251436867428),(-21757574346970227,-16318180760227671),(4923499043667862,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]
def ruleR00LRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 9, 8, 4, 5, 11, 0]⟩,(.cut 2 7 true (.side 9 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done
def boxR00LRLRR : Box := [(1179039625338073,2358079250676146),(339563412097365133,353711887601422013),(213995691998860318,215764251436867428),(-21757574346970227,-16318180760227671),(4923499043667862,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]
def ruleR00LRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 4, 10, 11, 2]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩] .done
def boxR00LRR : Box := [(0,2358079250676146),(339563412097365133,353711887601422013),(213995691998860318,215764251436867428),(-21757574346970227,-16318180760227671),(1236115599803336,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777)]
def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 9, 8, 4, 10, 11, 0]⟩,(.cut 2 7 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done
def boxR00R : Box := [(2358079250676146,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(1236115599803336,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 4, 10, 11, 2]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,215764251436867428),(-16318180760227671,-10878787173485114),(523417716180223,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777)]
def boxR01L : Box := [(0,2358079250676146),(339563412097365133,353711887601422013),(212227132560853208,215764251436867428),(-16318180760227671,-10878787173485114),(523417716180223,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777)]
def boxR01LL : Box := [(0,2358079250676146),(339563412097365133,353711887601422013),(212227132560853208,213995691998860318),(-16318180760227671,-10878787173485114),(523417716180223,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 4, 10, 11, 2]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩] .done
def boxR01LR : Box := [(0,2358079250676146),(339563412097365133,353711887601422013),(213995691998860318,215764251436867428),(-16318180760227671,-10878787173485114),(523417716180223,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777)]
def boxR01LRL : Box := [(0,2358079250676146),(339563412097365133,353711887601422013),(213995691998860318,215764251436867428),(-16318180760227671,-10878787173485114),(523417716180223,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]
def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 8, 4, 5, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩] .done
def boxR01LRR : Box := [(0,2358079250676146),(339563412097365133,353711887601422013),(213995691998860318,215764251436867428),(-16318180760227671,-10878787173485114),(523417716180223,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777)]
def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 8, 4, 10, 11]⟩,(.rotate 1 .terminal)⟩] .done
def boxR01R : Box := [(2358079250676146,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,215764251436867428),(-16318180760227671,-10878787173485114),(523417716180223,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 4, 10, 11, 2]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LRLL,boxR00LRLL),(ruleR00LRLRLL,boxR00LRLRLL),(ruleR00LRLRLR,boxR00LRLRLR),(ruleR00LRLRR,boxR00LRLRR),(ruleR00LRR,boxR00LRR),(ruleR00R,boxR00R),(ruleR01LL,boxR01LL),(ruleR01LRL,boxR01LRL),(ruleR01LRR,boxR01LRR),(ruleR01R,boxR01R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((926,445,2,0),boxR00),((926,445,3,0),boxR01)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 926 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 926 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit
theorem geometryR00LRLL : EfficientHigh.check ruleR00LRLL boxR00LRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLL boxR00LRLL).symm.trans geometryR00LRLL) hit
theorem geometryR00LRLRLL : EfficientHigh.check ruleR00LRLRLL boxR00LRLRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00LRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLRLL boxR00LRLRLL).symm.trans geometryR00LRLRLL) hit
theorem geometryR00LRLRLR : EfficientHigh.check ruleR00LRLRLR boxR00LRLRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00LRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLRLR boxR00LRLRLR).symm.trans geometryR00LRLRLR) hit
theorem areaR00LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRLRL 2 hit with left | right
  · exact areaR00LRLRLL p w left
  · exact areaR00LRLRLR p w right
theorem geometryR00LRLRR : EfficientHigh.check ruleR00LRLRR boxR00LRLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLRR boxR00LRLRR).symm.trans geometryR00LRLRR) hit
theorem areaR00LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRLR 0 hit with left | right
  · exact areaR00LRLRL p w left
  · exact areaR00LRLRR p w right
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRL 4 hit with left | right
  · exact areaR00LRLL p w left
  · exact areaR00LRLR p w right
theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 8 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (926,445,2,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit
theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit
theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (926,445,3,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
end FifthStrict.CloudMiddle.LateFirstP0926B000
