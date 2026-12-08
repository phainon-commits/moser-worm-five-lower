import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0159B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(0,14148475504056880),(196310097618789216,198078657056796327),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]
def boxR00L : Box := [(0,18864634005409174),(0,14148475504056880),(196310097618789216,198078657056796327),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,12916323731298582)]
def boxR00LL : Box := [(0,18864634005409174),(0,14148475504056880),(196310097618789216,198078657056796327),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,10763603109415485)]
def boxR00LLL : Box := [(0,18864634005409174),(0,14148475504056880),(196310097618789216,198078657056796327),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,9687242798473936)]
def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 7, 8]⟩,.terminal⟩] .done
def boxR00LLR : Box := [(0,18864634005409174),(0,14148475504056880),(196310097618789216,198078657056796327),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(9687242798473936,10763603109415485)]
def boxR00LLRL : Box := [(0,18864634005409174),(0,14148475504056880),(196310097618789216,198078657056796327),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,10878787173485113),(9687242798473936,10763603109415485)]
def boxR00LLRLL : Box := [(0,18864634005409174),(0,14148475504056880),(196310097618789216,198078657056796327),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,5439393586742556),(9687242798473936,10763603109415485)]
def ruleR00LLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 7, 8, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR00LLRLR : Box := [(0,18864634005409174),(0,14148475504056880),(196310097618789216,198078657056796327),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(9687242798473936,10763603109415485)]
def ruleR00LLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 7, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)
def boxR00LLRR : Box := [(0,18864634005409174),(0,14148475504056880),(196310097618789216,198078657056796327),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,10878787173485113),(9687242798473936,10763603109415485)]
def ruleR00LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 7, 8, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 8 true) .terminal .terminal))⟩] .done
def boxR00LR : Box := [(0,18864634005409174),(0,14148475504056880),(196310097618789216,198078657056796327),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(10763603109415485,12916323731298582)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10, 11]⟩,.terminal⟩] (.branch (0,1) .done .done)
def boxR00R : Box := [(0,18864634005409174),(0,14148475504056880),(196310097618789216,198078657056796327),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(12916323731298582,17221764975064777)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 7, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]
def boxR01L : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(169781706048682566,183930181552739446),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 10, 11]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR01R : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(183930181552739446,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]
def boxR01RL : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(183930181552739446,191004419304767886),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 10, 11]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR01RR : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]
def boxR01RRL : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(191004419304767886,194541538180782106),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]
def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 10, 11]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR01RRR : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(194541538180782106,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]
def boxR01RRRL : Box := [(0,18864634005409174),(56593902016227522,70742377520284402),(194541538180782106,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]
def ruleR01RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done
def boxR01RRRR : Box := [(0,18864634005409174),(70742377520284402,84890853024341283),(194541538180782106,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]
def boxR01RRRRL : Box := [(0,18864634005409174),(70742377520284402,84890853024341283),(194541538180782106,196310097618789216),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]
def ruleR01RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 10, 11]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR01RRRRR : Box := [(0,18864634005409174),(70742377520284402,84890853024341283),(196310097618789216,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]
def boxR01RRRRRL : Box := [(0,18864634005409174),(70742377520284402,84890853024341283),(196310097618789216,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,12916323731298582)]
def boxR01RRRRRLL : Box := [(0,18864634005409174),(70742377520284402,84890853024341283),(196310097618789216,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,10763603109415485)]
def ruleR01RRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 4]⟩,.terminal⟩] .done
def boxR01RRRRRLR : Box := [(0,18864634005409174),(70742377520284402,84890853024341283),(196310097618789216,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(10763603109415485,12916323731298582)]
def ruleR01RRRRRLR : FullHigh.Rule := .corner [⟨⟨9493184732869376,[0, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨4557491841765632,[0, 5, 12, 1, 4]⟩,.terminal⟩,⟨⟨58006917463292928,[0, 5, 12, 1, 7]⟩,.terminal⟩] (.branch (1,3) .done .done)
def boxR01RRRRRR : Box := [(0,18864634005409174),(70742377520284402,84890853024341283),(196310097618789216,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(12916323731298582,17221764975064777)]
def ruleR01RRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 1, 9, 7, 4, 11]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]
def boxR02L : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(169781706048682566,183930181552739446),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 10, 11]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR02R : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(183930181552739446,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]
def boxR02RL : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(183930181552739446,191004419304767886),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 10, 11]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR02RR : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 10, 11]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (2,3) .done (.branch (1,0) .done (.branch (1,3) .done .done))) .done))
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLL,boxR00LLL),(ruleR00LLRLL,boxR00LLRLL),(ruleR00LLRLR,boxR00LLRLR),(ruleR00LLRR,boxR00LLRR),(ruleR00LR,boxR00LR),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01RL,boxR01RL),(ruleR01RRL,boxR01RRL),(ruleR01RRRL,boxR01RRRL),(ruleR01RRRRL,boxR01RRRRL),(ruleR01RRRRRLL,boxR01RRRRRLL),(ruleR01RRRRRLR,boxR01RRRRRLR),(ruleR01RRRRRR,boxR01RRRRRR),(ruleR02L,boxR02L),(ruleR02RL,boxR02RL),(ruleR02RR,boxR02RR)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((159,439,1,0),boxR00),((159,738,3,0),boxR01),((159,738,18,0),boxR02)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 159 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 159 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit
theorem geometryR00LLRLL : EfficientHigh.check ruleR00LLRLL boxR00LLRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRLL boxR00LLRLL).symm.trans geometryR00LLRLL) hit
theorem geometryR00LLRLR : EfficientHigh.check ruleR00LLRLR boxR00LLRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00LLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRLR boxR00LLRLR).symm.trans geometryR00LLRLR) hit
theorem areaR00LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLRL 7 hit with left | right
  · exact areaR00LLRLL p w left
  · exact areaR00LLRLR p w right
theorem geometryR00LLRR : EfficientHigh.check ruleR00LLRR boxR00LLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRR boxR00LLRR).symm.trans geometryR00LLRR) hit
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLR 5 hit with left | right
  · exact areaR00LLRL p w left
  · exact areaR00LLRR p w right
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (159,439,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit
theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit
theorem geometryR01RRRL : EfficientHigh.check ruleR01RRRL boxR01RRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR01RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRL boxR01RRRL).symm.trans geometryR01RRRL) hit
theorem geometryR01RRRRL : EfficientHigh.check ruleR01RRRRL boxR01RRRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR01RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRL boxR01RRRRL).symm.trans geometryR01RRRRL) hit
theorem geometryR01RRRRRLL : EfficientHigh.check ruleR01RRRRRLL boxR01RRRRRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR01RRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRRLL boxR01RRRRRLL).symm.trans geometryR01RRRRRLL) hit
theorem geometryR01RRRRRLR : EfficientHigh.check ruleR01RRRRRLR boxR01RRRRRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR01RRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRRLR boxR01RRRRRLR).symm.trans geometryR01RRRRRLR) hit
theorem areaR01RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRRRL 8 hit with left | right
  · exact areaR01RRRRRLL p w left
  · exact areaR01RRRRRLR p w right
theorem geometryR01RRRRRR : EfficientHigh.check ruleR01RRRRRR boxR01RRRRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR01RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRRR boxR01RRRRRR).symm.trans geometryR01RRRRRR) hit
theorem areaR01RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRRR 8 hit with left | right
  · exact areaR01RRRRRL p w left
  · exact areaR01RRRRRR p w right
theorem areaR01RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRR 2 hit with left | right
  · exact areaR01RRRRL p w left
  · exact areaR01RRRRR p w right
theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRR 1 hit with left | right
  · exact areaR01RRRL p w left
  · exact areaR01RRRR p w right
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (159,738,3,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit
theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (159,738,18,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
end FifthStrict.CloudMiddle.LateFirstP0159B000
