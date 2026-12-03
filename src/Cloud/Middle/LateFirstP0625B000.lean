import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0625B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12906311328607013,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(56593902016227524,66026219018932111),(307729342213237151,308613621932240706),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12906311328607013,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12906311328607013,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12906311328607013,-8610882487532389),(0,5439393586742556),(-15069044353181680,-13992684042240132),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RLL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12906311328607013,-8610882487532389),(0,5439393586742556),(-15069044353181680,-14530864197710906),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RLLL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12906311328607013,-8610882487532389),(0,2719696793371278),(-15069044353181680,-14530864197710906),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR00RLLL : EfficientHigh.check ruleR00RLLL boxR00RLLL = true := by decide +kernel

theorem areaR00RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLLL boxR00RLLL).symm.trans geometryR00RLLL) hit

def boxR00RLLR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12906311328607013,-8610882487532389),(2719696793371278,5439393586742556),(-15069044353181680,-14530864197710906),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RLLR : EfficientHigh.check ruleR00RLLR boxR00RLLR = true := by decide +kernel

theorem areaR00RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLLR boxR00RLLR).symm.trans geometryR00RLLR) hit

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLL 5 hit with left | right
  · exact areaR00RLLL p w left
  · exact areaR00RLLR p w right

def boxR00RLR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12906311328607013,-8610882487532389),(0,5439393586742556),(-14530864197710906,-13992684042240132),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RLRL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12906311328607013,-8610882487532389),(0,2719696793371278),(-14530864197710906,-13992684042240132),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RLRLL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12906311328607013,-8610882487532389),(0,2719696793371278),(-14530864197710906,-13992684042240132),(0,2719696793371278),(-4305441243766195,0)]

def ruleR00RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRLL : EfficientHigh.check ruleR00RLRLL boxR00RLRLL = true := by decide +kernel

theorem areaR00RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLL boxR00RLRLL).symm.trans geometryR00RLRLL) hit

def boxR00RLRLR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12906311328607013,-8610882487532389),(0,2719696793371278),(-14530864197710906,-13992684042240132),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR00RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRLR : EfficientHigh.check ruleR00RLRLR boxR00RLRLR = true := by decide +kernel

theorem areaR00RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLR boxR00RLRLR).symm.trans geometryR00RLRLR) hit

theorem areaR00RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRL 7 hit with left | right
  · exact areaR00RLRLL p w left
  · exact areaR00RLRLR p w right

def boxR00RLRR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12906311328607013,-8610882487532389),(2719696793371278,5439393586742556),(-14530864197710906,-13992684042240132),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRR : EfficientHigh.check ruleR00RLRR boxR00RLRR = true := by decide +kernel

theorem areaR00RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRR boxR00RLRR).symm.trans geometryR00RLRR) hit

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLR 5 hit with left | right
  · exact areaR00RLRL p w left
  · exact areaR00RLRR p w right

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12906311328607013,-8610882487532389),(0,5439393586742556),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RRL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12906311328607013,-8610882487532389),(0,5439393586742556),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RRLL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12906311328607013,-8610882487532389),(0,2719696793371278),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RRLLL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12906311328607013,-8610882487532389),(0,2719696793371278),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,0)]

def ruleR00RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done (.branch (0,3) .done .done))) .done)) .done)

theorem geometryR00RRLLL : EfficientHigh.check ruleR00RRLLL boxR00RRLLL = true := by decide +kernel

theorem areaR00RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLL boxR00RRLLL).symm.trans geometryR00RRLLL) hit

def boxR00RRLLR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12906311328607013,-8610882487532389),(0,2719696793371278),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR00RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLLR : EfficientHigh.check ruleR00RRLLR boxR00RRLLR = true := by decide +kernel

theorem areaR00RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLR boxR00RRLLR).symm.trans geometryR00RRLLR) hit

theorem areaR00RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLL 7 hit with left | right
  · exact areaR00RRLLL p w left
  · exact areaR00RRLLR p w right

def boxR00RRLR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12906311328607013,-8610882487532389),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR00RRLR : EfficientHigh.check ruleR00RRLR boxR00RRLR = true := by decide +kernel

theorem areaR00RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLR boxR00RRLR).symm.trans geometryR00RRLR) hit

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRL 5 hit with left | right
  · exact areaR00RRLL p w left
  · exact areaR00RRLR p w right

def boxR00RRR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12906311328607013,-8610882487532389),(0,5439393586742556),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RRRL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12906311328607013,-8610882487532389),(0,2719696793371278),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR00RRRL : EfficientHigh.check ruleR00RRRL boxR00RRRL = true := by decide +kernel

theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRL boxR00RRRL).symm.trans geometryR00RRRL) hit

def boxR00RRRR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12906311328607013,-8610882487532389),(2719696793371278,5439393586742556),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRR : EfficientHigh.check ruleR00RRRR boxR00RRRR = true := by decide +kernel

theorem areaR00RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRR boxR00RRRR).symm.trans geometryR00RRRR) hit

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRR 5 hit with left | right
  · exact areaR00RRRL p w left
  · exact areaR00RRRR p w right

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (625,1415,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,4773494948719257),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(307729342213237151,308613621932240706),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,4773494948719257),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,4773494948719257),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,4773494948719257),(-15069044353181680,-13992684042240132),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,4773494948719257),(-15069044353181680,-14530864197710906),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RLLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,4773494948719257),(-15069044353181680,-14530864197710906),(0,2719696793371278),(-4305441243766195,0)]

def boxR01RLLLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,2386747474359628),(-15069044353181680,-14530864197710906),(0,2719696793371278),(-4305441243766195,0)]

def ruleR01RLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RLLLL : EfficientHigh.check ruleR01RLLLL boxR01RLLLL = true := by decide +kernel

theorem areaR01RLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLLL boxR01RLLLL).symm.trans geometryR01RLLLL) hit

def boxR01RLLLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(2386747474359628,4773494948719257),(-15069044353181680,-14530864197710906),(0,2719696793371278),(-4305441243766195,0)]

def ruleR01RLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01RLLLR : EfficientHigh.check ruleR01RLLLR boxR01RLLLR = true := by decide +kernel

theorem areaR01RLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLLR boxR01RLLLR).symm.trans geometryR01RLLLR) hit

theorem areaR01RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLL 5 hit with left | right
  · exact areaR01RLLLL p w left
  · exact areaR01RLLLR p w right

def boxR01RLLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,4773494948719257),(-15069044353181680,-14530864197710906),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR01RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RLLR : EfficientHigh.check ruleR01RLLR boxR01RLLR = true := by decide +kernel

theorem areaR01RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLR boxR01RLLR).symm.trans geometryR01RLLR) hit

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLL 7 hit with left | right
  · exact areaR01RLLL p w left
  · exact areaR01RLLR p w right

def boxR01RLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,4773494948719257),(-14530864197710906,-13992684042240132),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RLRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,4773494948719257),(-14530864197710906,-13992684042240132),(0,2719696793371278),(-4305441243766195,0)]

def boxR01RLRLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,2386747474359628),(-14530864197710906,-13992684042240132),(0,2719696793371278),(-4305441243766195,0)]

def ruleR01RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RLRLL : EfficientHigh.check ruleR01RLRLL boxR01RLRLL = true := by decide +kernel

theorem areaR01RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLL boxR01RLRLL).symm.trans geometryR01RLRLL) hit

def boxR01RLRLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(2386747474359628,4773494948719257),(-14530864197710906,-13992684042240132),(0,2719696793371278),(-4305441243766195,0)]

def ruleR01RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01RLRLR : EfficientHigh.check ruleR01RLRLR boxR01RLRLR = true := by decide +kernel

theorem areaR01RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLR boxR01RLRLR).symm.trans geometryR01RLRLR) hit

theorem areaR01RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRL 5 hit with left | right
  · exact areaR01RLRLL p w left
  · exact areaR01RLRLR p w right

def boxR01RLRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,4773494948719257),(-14530864197710906,-13992684042240132),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR01RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR01RLRR : EfficientHigh.check ruleR01RLRR boxR01RLRR = true := by decide +kernel

theorem areaR01RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRR boxR01RLRR).symm.trans geometryR01RLRR) hit

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLR 7 hit with left | right
  · exact areaR01RLRL p w left
  · exact areaR01RLRR p w right

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,4773494948719257),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,4773494948719257),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RRLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,4773494948719257),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,0)]

def boxR01RRLLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,2386747474359628),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,0)]

def boxR01RRLLLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,2386747474359628),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01RRLLLLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,2386747474359628),(-13992684042240132,-13723593964504745),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01RRLLLLLL : Box := [(66026219018932111,70742377520284405),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,2386747474359628),(-13992684042240132,-13723593964504745),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01RRLLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRLLLLLL : EfficientHigh.check ruleR01RRLLLLLL boxR01RRLLLLLL = true := by decide +kernel

theorem areaR01RRLLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLLLLL boxR01RRLLLLLL).symm.trans geometryR01RRLLLLLL) hit

def boxR01RRLLLLLR : Box := [(70742377520284405,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,2386747474359628),(-13992684042240132,-13723593964504745),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01RRLLLLLRL : Box := [(70742377520284405,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-10486061756763361),(0,2386747474359628),(-13992684042240132,-13723593964504745),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01RRLLLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRLLLLLRL : EfficientHigh.check ruleR01RRLLLLLRL boxR01RRLLLLLRL = true := by decide +kernel

theorem areaR01RRLLLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLLLLRL boxR01RRLLLLLRL).symm.trans geometryR01RRLLLLLRL) hit

def boxR01RRLLLLLRR : Box := [(70742377520284405,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-10486061756763361,-8610882487532389),(0,2386747474359628),(-13992684042240132,-13723593964504745),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01RRLLLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RRLLLLLRR : EfficientHigh.check ruleR01RRLLLLLRR boxR01RRLLLLLRR = true := by decide +kernel

theorem areaR01RRLLLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLLLLRR boxR01RRLLLLLRR).symm.trans geometryR01RRLLLLLRR) hit

theorem areaR01RRLLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLLLLLR 4 hit with left | right
  · exact areaR01RRLLLLLRL p w left
  · exact areaR01RRLLLLLRR p w right

theorem areaR01RRLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLLLLL 0 hit with left | right
  · exact areaR01RRLLLLLL p w left
  · exact areaR01RRLLLLLR p w right

def boxR01RRLLLLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,2386747474359628),(-13723593964504745,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01RRLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01RRLLLLR : EfficientHigh.check ruleR01RRLLLLR boxR01RRLLLLR = true := by decide +kernel

theorem areaR01RRLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLLLR boxR01RRLLLLR).symm.trans geometryR01RRLLLLR) hit

theorem areaR01RRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLLLL 6 hit with left | right
  · exact areaR01RRLLLLL p w left
  · exact areaR01RRLLLLR p w right

def boxR01RRLLLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,2386747474359628),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01RRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,0) .done .done))

theorem geometryR01RRLLLR : EfficientHigh.check ruleR01RRLLLR boxR01RRLLLR = true := by decide +kernel

theorem areaR01RRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLLR boxR01RRLLLR).symm.trans geometryR01RRLLLR) hit

theorem areaR01RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLLL 8 hit with left | right
  · exact areaR01RRLLLL p w left
  · exact areaR01RRLLLR p w right

def boxR01RRLLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(2386747474359628,4773494948719257),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,0)]

def ruleR01RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRLLR : EfficientHigh.check ruleR01RRLLR boxR01RRLLR = true := by decide +kernel

theorem areaR01RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLR boxR01RRLLR).symm.trans geometryR01RRLLR) hit

theorem areaR01RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLL 5 hit with left | right
  · exact areaR01RRLLL p w left
  · exact areaR01RRLLR p w right

def boxR01RRLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,4773494948719257),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR01RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRLR : EfficientHigh.check ruleR01RRLR boxR01RRLR = true := by decide +kernel

theorem areaR01RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLR boxR01RRLR).symm.trans geometryR01RRLR) hit

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRL 7 hit with left | right
  · exact areaR01RRLL p w left
  · exact areaR01RRLR p w right

def boxR01RRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,4773494948719257),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 6 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (625,1415,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(66026219018932111,75458536021636699),(307729342213237151,308613621932240706),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR02RL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-15069044353181680,-13992684042240132),(0,5439393586742556),(-4305441243766195,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR02RRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,0)]

def boxR02RRLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,0)]

def ruleR02RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RRLL : EfficientHigh.check ruleR02RRLL boxR02RRLL = true := by decide +kernel

theorem areaR02RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLL boxR02RRLL).symm.trans geometryR02RRLL) hit

def boxR02RRLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,0)]

def boxR02RRLRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,0)]

def boxR02RRLRLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02RRLRLLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02RRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRLRLLL : EfficientHigh.check ruleR02RRLRLLL boxR02RRLRLLL = true := by decide +kernel

theorem areaR02RRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLRLLL boxR02RRLRLLL).symm.trans geometryR02RRLRLLL) hit

def boxR02RRLRLLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02RRLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RRLRLLR : EfficientHigh.check ruleR02RRLRLLR boxR02RRLRLLR = true := by decide +kernel

theorem areaR02RRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLRLLR boxR02RRLRLLR).symm.trans geometryR02RRLRLLR) hit

theorem areaR02RRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRLRLL 4 hit with left | right
  · exact areaR02RRLRLLL p w left
  · exact areaR02RRLRLLR p w right

def boxR02RRLRLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02RRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,0) .done .done))

theorem geometryR02RRLRLR : EfficientHigh.check ruleR02RRLRLR boxR02RRLRLR = true := by decide +kernel

theorem areaR02RRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLRLR boxR02RRLRLR).symm.trans geometryR02RRLRLR) hit

theorem areaR02RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRLRL 8 hit with left | right
  · exact areaR02RRLRLL p w left
  · exact areaR02RRLRLR p w right

def boxR02RRLRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR02RRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR02RRLRR : EfficientHigh.check ruleR02RRLRR boxR02RRLRR = true := by decide +kernel

theorem areaR02RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLRR boxR02RRLRR).symm.trans geometryR02RRLRR) hit

theorem areaR02RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRLR 7 hit with left | right
  · exact areaR02RRLRL p w left
  · exact areaR02RRLRR p w right

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRL 5 hit with left | right
  · exact areaR02RRLL p w left
  · exact areaR02RRLR p w right

def boxR02RRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR02RRRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR02RRRLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR02RRRLLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02RRRLLLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02RRRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRLLLL : EfficientHigh.check ruleR02RRRLLLL boxR02RRRLLLL = true := by decide +kernel

theorem areaR02RRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLLLL boxR02RRRLLLL).symm.trans geometryR02RRRLLLL) hit

def boxR02RRRLLLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02RRRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRLLLR : EfficientHigh.check ruleR02RRRLLLR boxR02RRRLLLR = true := by decide +kernel

theorem areaR02RRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLLLR boxR02RRRLLLR).symm.trans geometryR02RRRLLLR) hit

theorem areaR02RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRLLL 4 hit with left | right
  · exact areaR02RRRLLLL p w left
  · exact areaR02RRRLLLR p w right

def boxR02RRRLLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RRRLLRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02RRRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRLLRL : EfficientHigh.check ruleR02RRRLLRL boxR02RRRLLRL = true := by decide +kernel

theorem areaR02RRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLLRL boxR02RRRLLRL).symm.trans geometryR02RRRLLRL) hit

def boxR02RRRLLRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02RRRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02RRRLLRR : EfficientHigh.check ruleR02RRRLLRR boxR02RRRLLRR = true := by decide +kernel

theorem areaR02RRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLLRR boxR02RRRLLRR).symm.trans geometryR02RRRLLRR) hit

theorem areaR02RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRLLR 4 hit with left | right
  · exact areaR02RRRLLRL p w left
  · exact areaR02RRRLLRR p w right

theorem areaR02RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRLL 8 hit with left | right
  · exact areaR02RRRLLL p w left
  · exact areaR02RRRLLR p w right

def boxR02RRRLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR02RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRLR : EfficientHigh.check ruleR02RRRLR boxR02RRRLR = true := by decide +kernel

theorem areaR02RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLR boxR02RRRLR).symm.trans geometryR02RRRLR) hit

theorem areaR02RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRL 7 hit with left | right
  · exact areaR02RRRLL p w left
  · exact areaR02RRRLR p w right

def boxR02RRRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR02RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02RRRR : EfficientHigh.check ruleR02RRRR boxR02RRRR = true := by decide +kernel

theorem areaR02RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRR boxR02RRRR).symm.trans geometryR02RRRR) hit

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRR 5 hit with left | right
  · exact areaR02RRRL p w left
  · exact areaR02RRRR p w right

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (625,1415,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-12361235981962749,-8610882487532389),(0,4773487742959854),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR03L : Box := [(66026219018932111,75458536021636699),(307729342213237151,308613621932240706),(7074237752028440,14148475504056880),(0,2719696793371278),(-12361235981962749,-8610882487532389),(0,4773487742959854),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-12361235981962749,-8610882487532389),(0,4773487742959854),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR03RL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-12361235981962749,-8610882487532389),(0,4773487742959854),(-15069044353181680,-13992684042240132),(0,5439393586742556),(-4305441243766195,0)]

def boxR03RLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-12361235981962749,-8610882487532389),(0,4773487742959854),(-15069044353181680,-14530864197710906),(0,5439393586742556),(-4305441243766195,0)]

def boxR03RLLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-12361235981962749,-8610882487532389),(0,4773487742959854),(-15069044353181680,-14530864197710906),(0,2719696793371278),(-4305441243766195,0)]

def ruleR03RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)

theorem geometryR03RLLL : EfficientHigh.check ruleR03RLLL boxR03RLLL = true := by decide +kernel

theorem areaR03RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLLL boxR03RLLL).symm.trans geometryR03RLLL) hit

def boxR03RLLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-12361235981962749,-8610882487532389),(0,4773487742959854),(-15069044353181680,-14530864197710906),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR03RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03RLLR : EfficientHigh.check ruleR03RLLR boxR03RLLR = true := by decide +kernel

theorem areaR03RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLLR boxR03RLLR).symm.trans geometryR03RLLR) hit

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLL 7 hit with left | right
  · exact areaR03RLLL p w left
  · exact areaR03RLLR p w right

def boxR03RLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-12361235981962749,-8610882487532389),(0,4773487742959854),(-14530864197710906,-13992684042240132),(0,5439393586742556),(-4305441243766195,0)]

def boxR03RLRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-12361235981962749,-8610882487532389),(0,4773487742959854),(-14530864197710906,-13992684042240132),(0,2719696793371278),(-4305441243766195,0)]

def ruleR03RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)

theorem geometryR03RLRL : EfficientHigh.check ruleR03RLRL boxR03RLRL = true := by decide +kernel

theorem areaR03RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRL boxR03RLRL).symm.trans geometryR03RLRL) hit

def boxR03RLRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-12361235981962749,-8610882487532389),(0,4773487742959854),(-14530864197710906,-13992684042240132),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR03RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RLRR : EfficientHigh.check ruleR03RLRR boxR03RLRR = true := by decide +kernel

theorem areaR03RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRR boxR03RLRR).symm.trans geometryR03RLRR) hit

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLR 7 hit with left | right
  · exact areaR03RLRL p w left
  · exact areaR03RLRR p w right

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-12361235981962749,-8610882487532389),(0,4773487742959854),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR03RRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-12361235981962749,-8610882487532389),(0,4773487742959854),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,0)]

def boxR03RRLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-12361235981962749,-8610882487532389),(0,4773487742959854),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,0)]

def ruleR03RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,0) (.branch (0,1) .done (.branch (0,0) .done .done)) .done) .done)

theorem geometryR03RRLL : EfficientHigh.check ruleR03RRLL boxR03RRLL = true := by decide +kernel

theorem areaR03RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLL boxR03RRLL).symm.trans geometryR03RRLL) hit

def boxR03RRLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-12361235981962749,-8610882487532389),(0,4773487742959854),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR03RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RRLR : EfficientHigh.check ruleR03RRLR boxR03RRLR = true := by decide +kernel

theorem areaR03RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLR boxR03RRLR).symm.trans geometryR03RRLR) hit

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRL 7 hit with left | right
  · exact areaR03RRLL p w left
  · exact areaR03RRLR p w right

def boxR03RRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-12361235981962749,-8610882487532389),(0,4773487742959854),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 6 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (625,1415,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(66026219018932111,75458536021636699),(307729342213237151,308613621932240706),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR04RL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-15069044353181680,-13992684042240132),(0,5439393586742556),(-4305441243766195,0)]

def boxR04RLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-15069044353181680,-14530864197710906),(0,5439393586742556),(-4305441243766195,0)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit

def boxR04RLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-14530864197710906,-13992684042240132),(0,5439393586742556),(-4305441243766195,0)]

def boxR04RLRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-14530864197710906,-13992684042240132),(0,5439393586742556),(-4305441243766195,0)]

def ruleR04RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04RLRL : EfficientHigh.check ruleR04RLRL boxR04RLRL = true := by decide +kernel

theorem areaR04RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRL boxR04RLRL).symm.trans geometryR04RLRL) hit

def boxR04RLRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-14530864197710906,-13992684042240132),(0,5439393586742556),(-4305441243766195,0)]

def boxR04RLRRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-14530864197710906,-13992684042240132),(0,2719696793371278),(-4305441243766195,0)]

def ruleR04RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done)

theorem geometryR04RLRRL : EfficientHigh.check ruleR04RLRRL boxR04RLRRL = true := by decide +kernel

theorem areaR04RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRRL boxR04RLRRL).symm.trans geometryR04RLRRL) hit

def boxR04RLRRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-14530864197710906,-13992684042240132),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR04RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR04RLRRR : EfficientHigh.check ruleR04RLRRR boxR04RLRRR = true := by decide +kernel

theorem areaR04RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRRR boxR04RLRRR).symm.trans geometryR04RLRRR) hit

theorem areaR04RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLRR 7 hit with left | right
  · exact areaR04RLRRL p w left
  · exact areaR04RLRRR p w right

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLR 5 hit with left | right
  · exact areaR04RLRL p w left
  · exact areaR04RLRR p w right

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR04RRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,0)]

def boxR04RRLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,0)]

def ruleR04RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04RRLL : EfficientHigh.check ruleR04RRLL boxR04RRLL = true := by decide +kernel

theorem areaR04RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLL boxR04RRLL).symm.trans geometryR04RRLL) hit

def boxR04RRLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,0)]

def boxR04RRLRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,0)]

def ruleR04RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04RRLRL : EfficientHigh.check ruleR04RRLRL boxR04RRLRL = true := by decide +kernel

theorem areaR04RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRL boxR04RRLRL).symm.trans geometryR04RRLRL) hit

def boxR04RRLRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR04RRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRLRR : EfficientHigh.check ruleR04RRLRR boxR04RRLRR = true := by decide +kernel

theorem areaR04RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRR boxR04RRLRR).symm.trans geometryR04RRLRR) hit

theorem areaR04RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLR 7 hit with left | right
  · exact areaR04RRLRL p w left
  · exact areaR04RRLRR p w right

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRL 5 hit with left | right
  · exact areaR04RRLL p w left
  · exact areaR04RRLR p w right

def boxR04RRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR04RRRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR04RRRLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def ruleR04RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRLL : EfficientHigh.check ruleR04RRRLL boxR04RRRLL = true := by decide +kernel

theorem areaR04RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLL boxR04RRRLL).symm.trans geometryR04RRRLL) hit

def boxR04RRRLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR04RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 11, 5]⟩,.terminal⟩] .done

theorem geometryR04RRRLR : EfficientHigh.check ruleR04RRRLR boxR04RRRLR = true := by decide +kernel

theorem areaR04RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLR boxR04RRRLR).symm.trans geometryR04RRRLR) hit

theorem areaR04RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRL 7 hit with left | right
  · exact areaR04RRRLL p w left
  · exact areaR04RRRLR p w right

def boxR04RRRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR04RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04RRRR : EfficientHigh.check ruleR04RRRR boxR04RRRR = true := by decide +kernel

theorem areaR04RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRR boxR04RRRR).symm.trans geometryR04RRRR) hit

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRR 5 hit with left | right
  · exact areaR04RRRL p w left
  · exact areaR04RRRR p w right

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 6 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (625,1415,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-10322942819411882,-8610882487532389),(6799241983428195,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-10322942819411882,-8610882487532389),(6799241983428195,7479166181771014),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨55009976311496960,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨17047617726430976,[0, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-10322942819411882,-8610882487532389),(7479166181771014,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (625,1424,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(16318180760227669,19037877553598947),(-11678935594384537,-8610882487532389),(5439393586742556,8159090380113834),(-15069044353181680,-13035875926718789),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06L : Box := [(66026219018932111,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(16318180760227669,19037877553598947),(-11678935594384537,-8610882487532389),(5439393586742556,8159090380113834),(-15069044353181680,-14052460139950235),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨55009976311496960,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨17047617726430976,[0, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(66026219018932111,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(16318180760227669,19037877553598947),(-11678935594384537,-8610882487532389),(5439393586742556,8159090380113834),(-14052460139950235,-13035875926718789),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RL : Box := [(66026219018932111,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(16318180760227669,19037877553598947),(-11678935594384537,-8610882487532389),(5439393586742556,6799241983428195),(-14052460139950235,-13035875926718789),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨55009976311496960,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨17047617726430976,[0, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(66026219018932111,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(16318180760227669,19037877553598947),(-11678935594384537,-8610882487532389),(6799241983428195,8159090380113834),(-14052460139950235,-13035875926718789),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RRL : Box := [(66026219018932111,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(16318180760227669,19037877553598947),(-11678935594384537,-8610882487532389),(6799241983428195,8159090380113834),(-14052460139950235,-13544168033334512),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨55009976311496960,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨17047617726430976,[0, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit

def boxR06RRR : Box := [(66026219018932111,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(16318180760227669,19037877553598947),(-11678935594384537,-8610882487532389),(6799241983428195,8159090380113834),(-13544168033334512,-13035875926718789),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,1) (.branch (0,0) (.branch (1,0) .done .done) .done) .done))

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 6 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (625,1424,22,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,75458536021636699),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11015156890777833,-8610882487532389),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 3, 1, 11, 5]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (625,1424,23,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR08L : Box := [(56593902016227524,66026219018932111),(307729342213237151,308613621932240706),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR08RL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def boxR08RLL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-12378143575827809),(0,5439393586742556),(-4305441243766195,0)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit

def boxR08RLR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def boxR08RLRL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def boxR08RLRLL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,0)]

def ruleR08RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRLL : EfficientHigh.check ruleR08RLRLL boxR08RLRLL = true := by decide +kernel

theorem areaR08RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRLL boxR08RLRLL).symm.trans geometryR08RLRLL) hit

def boxR08RLRLR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR08RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRLR : EfficientHigh.check ruleR08RLRLR boxR08RLRLR = true := by decide +kernel

theorem areaR08RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRLR boxR08RLRLR).symm.trans geometryR08RLRLR) hit

theorem areaR08RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRL 7 hit with left | right
  · exact areaR08RLRLL p w left
  · exact areaR08RLRLR p w right

def boxR08RLRR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def ruleR08RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 8, 10, 1, 5, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08RLRR : EfficientHigh.check ruleR08RLRR boxR08RLRR = true := by decide +kernel

theorem areaR08RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRR boxR08RLRR).symm.trans geometryR08RLRR) hit

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLR 5 hit with left | right
  · exact areaR08RLRL p w left
  · exact areaR08RLRR p w right

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR08RRL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]

def boxR08RRLL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]

def boxR08RRLLL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,0)]

def ruleR08RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLLL : EfficientHigh.check ruleR08RRLLL boxR08RRLLL = true := by decide +kernel

theorem areaR08RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLL boxR08RRLLL).symm.trans geometryR08RRLLL) hit

def boxR08RRLLR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR08RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLLR : EfficientHigh.check ruleR08RRLLR boxR08RRLLR = true := by decide +kernel

theorem areaR08RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLR boxR08RRLLR).symm.trans geometryR08RRLLR) hit

theorem areaR08RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLL 7 hit with left | right
  · exact areaR08RRLLL p w left
  · exact areaR08RRLLR p w right

def boxR08RRLR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]

def ruleR08RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLR : EfficientHigh.check ruleR08RRLR boxR08RRLR = true := by decide +kernel

theorem areaR08RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLR boxR08RRLR).symm.trans geometryR08RRLR) hit

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRL 5 hit with left | right
  · exact areaR08RRLL p w left
  · exact areaR08RRLR p w right

def boxR08RRR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,3) .done (.branch (2,0) (.branch (0,3) .done .done) .done)) .done)

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 6 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (625,1480,17,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨24671775176641280,[0, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30102201873371904,[1, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨17283616987914752,[5, 12, 0, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(70742377520284405,75458536021636699),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR09RL : Box := [(70742377520284405,75458536021636699),(310382181370247816,310824321229749594),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨24671775176641280,[0, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30102201873371904,[1, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨17283616987914752,[5, 12, 0, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit

def boxR09RR : Box := [(70742377520284405,75458536021636699),(310824321229749594,311266461089251372),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR09RRL : Box := [(70742377520284405,75458536021636699),(310824321229749594,311266461089251372),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit

def boxR09RRR : Box := [(70742377520284405,75458536021636699),(310824321229749594,311266461089251372),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨24671775176641280,[0, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30102201873371904,[1, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨17283616987914752,[5, 12, 0, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (1,1) .done (.branch (2,1) .done .done)))

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (625,1504,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(68384298269608258,68973818082277294),(309940041510746038,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7803612254326228),(9518938776799473,10878787173485113),(-12916323731298583,-11792883150140473),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨71562849431099136,[0, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨494744606828800,[0, 2, 1, 3, 5]⟩,.terminal⟩] (.branch (0,1) (.branch (1,3) .done (.branch (0,3) (.branch (0,0) .done .done) .done)) .done)

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (625,1644,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(68384298269608258,69563337894946331),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-12916323731298583,-11665400295920451),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 3, 5]⟩,.terminal⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (625,1644,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(68384298269608258,69563337894946331),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-12916323731298583,-11449179955794602),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (625,1644,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(69563337894946331,70742377520284405),(310824321229749594,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7803612254326228),(9518938776799473,10878787173485113),(-12916323731298583,-11962029705233224),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(69563337894946331,70152857707615368),(310824321229749594,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7803612254326228),(9518938776799473,10878787173485113),(-12916323731298583,-11962029705233224),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(69563337894946331,70152857707615368),(310824321229749594,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,16658142859399078),(-8072702332061615,-7803612254326228),(9518938776799473,10878787173485113),(-12916323731298583,-11962029705233224),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(69563337894946331,70152857707615368),(310824321229749594,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,16488161809813373),(-8072702332061615,-7803612254326228),(9518938776799473,10878787173485113),(-12916323731298583,-11962029705233224),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13LLLL : Box := [(69563337894946331,70152857707615368),(310824321229749594,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,16488161809813373),(-8072702332061615,-7803612254326228),(9518938776799473,10878787173485113),(-12916323731298583,-11962029705233224),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR13LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 10, 11, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR13LLLL : EfficientHigh.check ruleR13LLLL boxR13LLLL = true := by decide +kernel

theorem areaR13LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLLL boxR13LLLL).symm.trans geometryR13LLLL) hit

def boxR13LLLR : Box := [(69563337894946331,70152857707615368),(310824321229749594,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,16488161809813373),(-8072702332061615,-7803612254326228),(9518938776799473,10878787173485113),(-12916323731298583,-11962029705233224),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR13LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 3, 5]⟩,.terminal⟩] .done

theorem geometryR13LLLR : EfficientHigh.check ruleR13LLLR boxR13LLLR = true := by decide +kernel

theorem areaR13LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLLR boxR13LLLR).symm.trans geometryR13LLLR) hit

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LLL 8 hit with left | right
  · exact areaR13LLLL p w left
  · exact areaR13LLLR p w right

def boxR13LLR : Box := [(69563337894946331,70152857707615368),(310824321229749594,311266461089251372),(3537118876014220,7074237752028440),(16488161809813373,16658142859399078),(-8072702332061615,-7803612254326228),(9518938776799473,10878787173485113),(-12916323731298583,-11962029705233224),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨71489775618772992,[0, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨567818419154944,[0, 2, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 3 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(69563337894946331,70152857707615368),(310824321229749594,311266461089251372),(3537118876014220,7074237752028440),(16658142859399078,16998104958570488),(-8072702332061615,-7803612254326228),(9518938776799473,10878787173485113),(-12916323731298583,-11962029705233224),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨71489775618772992,[0, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨567818419154944,[0, 2, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70152857707615368,70742377520284405),(310824321229749594,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7803612254326228),(9518938776799473,10878787173485113),(-12916323731298583,-11962029705233224),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨71489775618772992,[0, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨567818419154944,[0, 2, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (625,1648,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-12916323731298583,-11424346747161311),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (625,1661,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(360920635865292,2719696793371278),(-5779505430601577,-4305441243766195),(0,2355683085281908),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-4305441243766195,0)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (625,1685,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0625B000
