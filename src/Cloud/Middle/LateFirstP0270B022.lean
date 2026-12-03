import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0270B022
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-21757574346970227,-16318180760227671),(2664357642014060,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-21757574346970227,-16318180760227671),(2664357642014060,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(2664357642014060,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(2664357642014060,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(2664357642014060,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00RRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(2664357642014060,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00RRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(2664357642014060,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00RRLLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(10611356628042660,12379916066049770),(-21757574346970227,-16318180760227671),(2664357642014060,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR00RRLLL : EfficientHigh.check ruleR00RRLLL boxR00RRLLL = true := by decide +kernel

theorem areaR00RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLL boxR00RRLLL).symm.trans geometryR00RRLLL) hit

def boxR00RRLLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(2664357642014060,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00RRLLRL : Box := [(14148475504056880,15327515129394953),(113187804032455044,120262041784483484),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(2664357642014060,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00RRLLRLL : Box := [(14148475504056880,15327515129394953),(113187804032455044,120262041784483484),(12379916066049770,13264195785053325),(-21757574346970227,-16318180760227671),(2664357642014060,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00RRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR00RRLLRLL : EfficientHigh.check ruleR00RRLLRLL boxR00RRLLRLL = true := by decide +kernel

theorem areaR00RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRLL boxR00RRLLRLL).symm.trans geometryR00RRLLRLL) hit

def boxR00RRLLRLR : Box := [(14148475504056880,15327515129394953),(113187804032455044,120262041784483484),(13264195785053325,14148475504056880),(-21757574346970227,-16318180760227671),(2664357642014060,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00RRLLRLRL : Box := [(14148475504056880,15327515129394953),(113187804032455044,120262041784483484),(13264195785053325,14148475504056880),(-21757574346970227,-16318180760227671),(2664357642014060,5637620064773224),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00RRLLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLLRLRL : EfficientHigh.check ruleR00RRLLRLRL boxR00RRLLRLRL = true := by decide +kernel

theorem areaR00RRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRLRL boxR00RRLLRLRL).symm.trans geometryR00RRLLRLRL) hit

def boxR00RRLLRLRR : Box := [(14148475504056880,15327515129394953),(113187804032455044,120262041784483484),(13264195785053325,14148475504056880),(-21757574346970227,-16318180760227671),(5637620064773224,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00RRLLRLRRL : Box := [(14148475504056880,15327515129394953),(113187804032455044,120262041784483484),(13264195785053325,14148475504056880),(-21757574346970227,-16318180760227671),(5637620064773224,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00RRLLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLLRLRRL : EfficientHigh.check ruleR00RRLLRLRRL boxR00RRLLRLRRL = true := by decide +kernel

theorem areaR00RRLLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRLRRL boxR00RRLLRLRRL).symm.trans geometryR00RRLLRLRRL) hit

def boxR00RRLLRLRRR : Box := [(14148475504056880,15327515129394953),(113187804032455044,120262041784483484),(13264195785053325,14148475504056880),(-21757574346970227,-16318180760227671),(5637620064773224,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00RRLLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR00RRLLRLRRR : EfficientHigh.check ruleR00RRLLRLRRR boxR00RRLLRLRRR = true := by decide +kernel

theorem areaR00RRLLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRLRRR boxR00RRLLRLRRR).symm.trans geometryR00RRLLRLRRR) hit

theorem areaR00RRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLRLRR 8 hit with left | right
  · exact areaR00RRLLRLRRL p w left
  · exact areaR00RRLLRLRRR p w right

theorem areaR00RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLRLR 4 hit with left | right
  · exact areaR00RRLLRLRL p w left
  · exact areaR00RRLLRLRR p w right

theorem areaR00RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLRL 2 hit with left | right
  · exact areaR00RRLLRLL p w left
  · exact areaR00RRLLRLR p w right

def boxR00RRLLRR : Box := [(15327515129394953,16506554754733027),(113187804032455044,120262041784483484),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(2664357642014060,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00RRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR00RRLLRR : EfficientHigh.check ruleR00RRLLRR boxR00RRLLRR = true := by decide +kernel

theorem areaR00RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRR boxR00RRLLRR).symm.trans geometryR00RRLLRR) hit

theorem areaR00RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLR 0 hit with left | right
  · exact areaR00RRLLRL p w left
  · exact areaR00RRLLRR p w right

theorem areaR00RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLL 2 hit with left | right
  · exact areaR00RRLLL p w left
  · exact areaR00RRLLR p w right

def boxR00RRLR : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(2664357642014060,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLR : EfficientHigh.check ruleR00RRLR boxR00RRLR = true := by decide +kernel

theorem areaR00RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLR boxR00RRLR).symm.trans geometryR00RRLR) hit

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRL 1 hit with left | right
  · exact areaR00RRLL p w left
  · exact areaR00RRLR p w right

def boxR00RRR : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(2664357642014060,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 0 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (270,24541,17,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(1620058636963747,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-16318180760227671,-10878787173485114),(1620058636963747,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(1620058636963747,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(1620058636963747,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(1620058636963747,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01RRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(1620058636963747,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01RRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(1620058636963747,5115470562248067),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR01RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RRLL : EfficientHigh.check ruleR01RRLL boxR01RRLL = true := by decide +kernel

theorem areaR01RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLL boxR01RRLL).symm.trans geometryR01RRLL) hit

def boxR01RRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(5115470562248067,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01RRLRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,12379916066049770),(-16318180760227671,-10878787173485114),(5115470562248067,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR01RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01RRLRL : EfficientHigh.check ruleR01RRLRL boxR01RRLRL = true := by decide +kernel

theorem areaR01RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRL boxR01RRLRL).symm.trans geometryR01RRLRL) hit

def boxR01RRLRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(5115470562248067,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01RRLRRL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(5115470562248067,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01RRLRRLL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,13264195785053325),(-16318180760227671,-10878787173485114),(5115470562248067,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR01RRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01RRLRRLL : EfficientHigh.check ruleR01RRLRRLL boxR01RRLRRLL = true := by decide +kernel

theorem areaR01RRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRLL boxR01RRLRRLL).symm.trans geometryR01RRLRRLL) hit

def boxR01RRLRRLR : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(13264195785053325,14148475504056880),(-16318180760227671,-10878787173485114),(5115470562248067,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR01RRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) (.branch (1,3) (.branch (0,0) (.branch (2,0) (.branch (1,0) .done .done) .done) .done) .done) .done)) .done)

theorem geometryR01RRLRRLR : EfficientHigh.check ruleR01RRLRRLR boxR01RRLRRLR = true := by decide +kernel

theorem areaR01RRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRLR boxR01RRLRRLR).symm.trans geometryR01RRLRRLR) hit

theorem areaR01RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRL 2 hit with left | right
  · exact areaR01RRLRRLL p w left
  · exact areaR01RRLRRLR p w right

def boxR01RRLRRR : Box := [(15327515129394953,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(5115470562248067,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR01RRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01RRLRRR : EfficientHigh.check ruleR01RRLRRR boxR01RRLRRR = true := by decide +kernel

theorem areaR01RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRR boxR01RRLRRR).symm.trans geometryR01RRLRRR) hit

theorem areaR01RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRR 0 hit with left | right
  · exact areaR01RRLRRL p w left
  · exact areaR01RRLRRR p w right

theorem areaR01RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLR 2 hit with left | right
  · exact areaR01RRLRL p w left
  · exact areaR01RRLRR p w right

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRL 4 hit with left | right
  · exact areaR01RRLL p w left
  · exact areaR01RRLR p w right

def boxR01RRR : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(1620058636963747,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 0 hit with left | right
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

theorem source_R01 : stationaryView.lookup (270,24541,18,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02RRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02RRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR02RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02RRLL : EfficientHigh.check ruleR02RRLL boxR02RRLL = true := by decide +kernel

theorem areaR02RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLL boxR02RRLL).symm.trans geometryR02RRLL) hit

def boxR02RRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR02RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02RRLR : EfficientHigh.check ruleR02RRLR boxR02RRLR = true := by decide +kernel

theorem areaR02RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLR boxR02RRLR).symm.trans geometryR02RRLR) hit

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRL 6 hit with left | right
  · exact areaR02RRLL p w left
  · exact areaR02RRLR p w right

def boxR02RRR : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 0 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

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

theorem source_R02 : stationaryView.lookup (270,24541,19,0) = some boxR02 := by native_decide

def boxR03 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(583868272970522,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(583868272970522,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(583868272970522,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(583868272970522,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(583868272970522,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03RRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(583868272970522,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03RRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(583868272970522,4597375380251455),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done .done))

theorem geometryR03RRLL : EfficientHigh.check ruleR03RRLL boxR03RRLL = true := by decide +kernel

theorem areaR03RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLL boxR03RRLL).symm.trans geometryR03RRLL) hit

def boxR03RRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4597375380251455,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 6, 4]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR03RRLR : EfficientHigh.check ruleR03RRLR boxR03RRLR = true := by decide +kernel

theorem areaR03RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLR boxR03RRLR).symm.trans geometryR03RRLR) hit

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRL 6 hit with left | right
  · exact areaR03RRLL p w left
  · exact areaR03RRLR p w right

def boxR03RRR : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(583868272970522,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 0 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (270,24541,20,0) = some boxR03 := by native_decide

def boxR04 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (270,24541,21,0) = some boxR04 := by native_decide

def boxR05 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(2376666977241692,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-16318180760227671,-10878787173485114),(2376666977241692,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(2376666977241692,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(2376666977241692,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(2376666977241692,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05RRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(2376666977241692,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05RRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(2376666977241692,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05RRLLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(10611356628042660,12379916066049770),(-16318180760227671,-10878787173485114),(2376666977241692,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05RRLLL : EfficientHigh.check ruleR05RRLLL boxR05RRLLL = true := by decide +kernel

theorem areaR05RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLLL boxR05RRLLL).symm.trans geometryR05RRLLL) hit

def boxR05RRLLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(2376666977241692,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05RRLLRL : Box := [(14148475504056880,15327515129394953),(113187804032455044,120262041784483484),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(2376666977241692,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05RRLLRLL : Box := [(14148475504056880,15327515129394953),(113187804032455044,120262041784483484),(12379916066049770,13264195785053325),(-16318180760227671,-10878787173485114),(2376666977241692,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05RRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05RRLLRLL : EfficientHigh.check ruleR05RRLLRLL boxR05RRLLRLL = true := by decide +kernel

theorem areaR05RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLLRLL boxR05RRLLRLL).symm.trans geometryR05RRLLRLL) hit

def boxR05RRLLRLR : Box := [(14148475504056880,15327515129394953),(113187804032455044,120262041784483484),(13264195785053325,14148475504056880),(-16318180760227671,-10878787173485114),(2376666977241692,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05RRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,1) .done .done) .done))

theorem geometryR05RRLLRLR : EfficientHigh.check ruleR05RRLLRLR boxR05RRLLRLR = true := by decide +kernel

theorem areaR05RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLLRLR boxR05RRLLRLR).symm.trans geometryR05RRLLRLR) hit

theorem areaR05RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRLLRL 2 hit with left | right
  · exact areaR05RRLLRLL p w left
  · exact areaR05RRLLRLR p w right

def boxR05RRLLRR : Box := [(15327515129394953,16506554754733027),(113187804032455044,120262041784483484),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(2376666977241692,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05RRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05RRLLRR : EfficientHigh.check ruleR05RRLLRR boxR05RRLLRR = true := by decide +kernel

theorem areaR05RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLLRR boxR05RRLLRR).symm.trans geometryR05RRLLRR) hit

theorem areaR05RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRLLR 0 hit with left | right
  · exact areaR05RRLLRL p w left
  · exact areaR05RRLLRR p w right

theorem areaR05RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRLL 2 hit with left | right
  · exact areaR05RRLLL p w left
  · exact areaR05RRLLR p w right

def boxR05RRLR : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(2376666977241692,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RRLR : EfficientHigh.check ruleR05RRLR boxR05RRLR = true := by decide +kernel

theorem areaR05RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLR boxR05RRLR).symm.trans geometryR05RRLR) hit

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRL 1 hit with left | right
  · exact areaR05RRLL p w left
  · exact areaR05RRLR p w right

def boxR05RRR : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(2376666977241692,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 0 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (270,24541,23,0) = some boxR05 := by native_decide

def boxR06 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (270,24542,17,0) = some boxR06 := by native_decide

def boxR07 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (270,24542,19,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08L : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08RL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨51693487069987328,[2, 1, 11, 4, 7, 0, 9]⟩,.terminal⟩,⟨⟨20364106967940608,[0, 9, 2, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (270,25354,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(3842528127571797,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15253665276594076),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (270,25354,7,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(5531160373901738,8556635369012816),(-16318180760227671,-10878787173485114),(8610882487532388,14425866915710420),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (270,25354,9,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(3182237732092469,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (270,25354,27,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,10611356628042660),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(-9518938776799475,-8159090380113836),(2152720621883097,3527752454352454),(-10878787173485114,-8159090380113836),(2538821783984943,4305441243766194),(-5439393586742557,-4079545190056918),(2152720621883097,2690900777353871)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (270,25474,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(8842797190035550,10611356628042660),(-2719696793371279,0),(12916323731298582,13185413809033969),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(8842797190035550,9727076909039105),(-2719696793371279,0),(12916323731298582,13185413809033969),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨32700229622510336,[12, 0, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15012365299438080,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24344999115979520,[12, 0, 9, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(9727076909039105,10611356628042660),(-2719696793371279,0),(12916323731298582,13185413809033969),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

def boxR13RL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(9727076909039105,10611356628042660),(-2719696793371279,-1359848396685640),(12916323731298582,13185413809033969),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨32700229622510336,[12, 0, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15012365299438080,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24344999115979520,[12, 0, 9, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(9727076909039105,10611356628042660),(-1359848396685640,0),(12916323731298582,13185413809033969),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

def boxR13RRL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(9727076909039105,10611356628042660),(-1359848396685640,0),(12916323731298582,13185413809033969),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3229080932824645,3767261088295419)]

def boxR13RRLL : Box := [(9432317002704587,14148475504056880),(120262041784483484,123799160660497704),(9727076909039105,10611356628042660),(-1359848396685640,0),(12916323731298582,13185413809033969),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3229080932824645,3767261088295419)]

def boxR13RRLLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,123799160660497704),(9727076909039105,10611356628042660),(-1359848396685640,0),(12916323731298582,13185413809033969),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3229080932824645,3767261088295419)]

def boxR13RRLLLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,123799160660497704),(9727076909039105,10169216768540882),(-1359848396685640,0),(12916323731298582,13185413809033969),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3229080932824645,3767261088295419)]

def boxR13RRLLLLL : Box := [(9432317002704587,10611356628042660),(120262041784483484,123799160660497704),(9727076909039105,10169216768540882),(-1359848396685640,0),(12916323731298582,13185413809033969),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3229080932824645,3767261088295419)]

def boxR13RRLLLLLL : Box := [(9432317002704587,10611356628042660),(120262041784483484,123799160660497704),(9727076909039105,10169216768540882),(-1359848396685640,0),(12916323731298582,13185413809033969),(-2719696793371279,-1359848396685640),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3229080932824645,3767261088295419)]

def ruleR13RRLLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRLLLLLL : EfficientHigh.check ruleR13RRLLLLLL boxR13RRLLLLLL = true := by decide +kernel

theorem areaR13RRLLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLLLLL boxR13RRLLLLLL).symm.trans geometryR13RRLLLLLL) hit

def boxR13RRLLLLLR : Box := [(9432317002704587,10611356628042660),(120262041784483484,123799160660497704),(9727076909039105,10169216768540882),(-1359848396685640,0),(12916323731298582,13185413809033969),(-1359848396685640,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3229080932824645,3767261088295419)]

def ruleR13RRLLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR13RRLLLLLR : EfficientHigh.check ruleR13RRLLLLLR boxR13RRLLLLLR = true := by decide +kernel

theorem areaR13RRLLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLLLLR boxR13RRLLLLLR).symm.trans geometryR13RRLLLLLR) hit

theorem areaR13RRLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLLLL 5 hit with left | right
  · exact areaR13RRLLLLLL p w left
  · exact areaR13RRLLLLLR p w right

def boxR13RRLLLLR : Box := [(10611356628042660,11790396253380733),(120262041784483484,123799160660497704),(9727076909039105,10169216768540882),(-1359848396685640,0),(12916323731298582,13185413809033969),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3229080932824645,3767261088295419)]

def ruleR13RRLLLLR : FullHigh.Rule := .corner [⟨⟨32700229622510336,[12, 0, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15012365299438080,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24344999115979520,[12, 0, 9, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13RRLLLLR : EfficientHigh.check ruleR13RRLLLLR boxR13RRLLLLR = true := by decide +kernel

theorem areaR13RRLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLLLR boxR13RRLLLLR).symm.trans geometryR13RRLLLLR) hit

theorem areaR13RRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLLL 0 hit with left | right
  · exact areaR13RRLLLLL p w left
  · exact areaR13RRLLLLR p w right

def boxR13RRLLLR : Box := [(9432317002704587,11790396253380733),(120262041784483484,123799160660497704),(10169216768540882,10611356628042660),(-1359848396685640,0),(12916323731298582,13185413809033969),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3229080932824645,3767261088295419)]

def ruleR13RRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR13RRLLLR : EfficientHigh.check ruleR13RRLLLR boxR13RRLLLR = true := by decide +kernel

theorem areaR13RRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLLR boxR13RRLLLR).symm.trans geometryR13RRLLLR) hit

theorem areaR13RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLL 2 hit with left | right
  · exact areaR13RRLLLL p w left
  · exact areaR13RRLLLR p w right

def boxR13RRLLR : Box := [(11790396253380733,14148475504056880),(120262041784483484,123799160660497704),(9727076909039105,10611356628042660),(-1359848396685640,0),(12916323731298582,13185413809033969),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3229080932824645,3767261088295419)]

def ruleR13RRLLR : FullHigh.Rule := .corner [⟨⟨32700229622510336,[12, 0, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15012365299438080,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24344999115979520,[12, 0, 9, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13RRLLR : EfficientHigh.check ruleR13RRLLR boxR13RRLLR = true := by decide +kernel

theorem areaR13RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLR boxR13RRLLR).symm.trans geometryR13RRLLR) hit

theorem areaR13RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLL 0 hit with left | right
  · exact areaR13RRLLL p w left
  · exact areaR13RRLLR p w right

def boxR13RRLR : Box := [(9432317002704587,14148475504056880),(123799160660497704,127336279536511924),(9727076909039105,10611356628042660),(-1359848396685640,0),(12916323731298582,13185413809033969),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3229080932824645,3767261088295419)]

def boxR13RRLRL : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(9727076909039105,10611356628042660),(-1359848396685640,0),(12916323731298582,13185413809033969),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3229080932824645,3767261088295419)]

def boxR13RRLRLL : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(9727076909039105,10169216768540882),(-1359848396685640,0),(12916323731298582,13185413809033969),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3229080932824645,3767261088295419)]

def boxR13RRLRLLL : Box := [(9432317002704587,10611356628042660),(123799160660497704,127336279536511924),(9727076909039105,10169216768540882),(-1359848396685640,0),(12916323731298582,13185413809033969),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3229080932824645,3767261088295419)]

def boxR13RRLRLLLL : Box := [(9432317002704587,10611356628042660),(123799160660497704,127336279536511924),(9727076909039105,10169216768540882),(-1359848396685640,0),(12916323731298582,13185413809033969),(-2719696793371279,-1359848396685640),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3229080932824645,3767261088295419)]

def ruleR13RRLRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRLRLLLL : EfficientHigh.check ruleR13RRLRLLLL boxR13RRLRLLLL = true := by decide +kernel

theorem areaR13RRLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLRLLLL boxR13RRLRLLLL).symm.trans geometryR13RRLRLLLL) hit

def boxR13RRLRLLLR : Box := [(9432317002704587,10611356628042660),(123799160660497704,127336279536511924),(9727076909039105,10169216768540882),(-1359848396685640,0),(12916323731298582,13185413809033969),(-1359848396685640,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3229080932824645,3767261088295419)]

def ruleR13RRLRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR13RRLRLLLR : EfficientHigh.check ruleR13RRLRLLLR boxR13RRLRLLLR = true := by decide +kernel

theorem areaR13RRLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLRLLLR boxR13RRLRLLLR).symm.trans geometryR13RRLRLLLR) hit

theorem areaR13RRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLRLLL 5 hit with left | right
  · exact areaR13RRLRLLLL p w left
  · exact areaR13RRLRLLLR p w right

def boxR13RRLRLLR : Box := [(10611356628042660,11790396253380733),(123799160660497704,127336279536511924),(9727076909039105,10169216768540882),(-1359848396685640,0),(12916323731298582,13185413809033969),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3229080932824645,3767261088295419)]

def ruleR13RRLRLLR : FullHigh.Rule := .corner [⟨⟨32700229622510336,[12, 0, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15012365299438080,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24344999115979520,[12, 0, 9, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13RRLRLLR : EfficientHigh.check ruleR13RRLRLLR boxR13RRLRLLR = true := by decide +kernel

theorem areaR13RRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLRLLR boxR13RRLRLLR).symm.trans geometryR13RRLRLLR) hit

theorem areaR13RRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLRLL 0 hit with left | right
  · exact areaR13RRLRLLL p w left
  · exact areaR13RRLRLLR p w right

def boxR13RRLRLR : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10169216768540882,10611356628042660),(-1359848396685640,0),(12916323731298582,13185413809033969),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3229080932824645,3767261088295419)]

def ruleR13RRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR13RRLRLR : EfficientHigh.check ruleR13RRLRLR boxR13RRLRLR = true := by decide +kernel

theorem areaR13RRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLRLR boxR13RRLRLR).symm.trans geometryR13RRLRLR) hit

theorem areaR13RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLRL 2 hit with left | right
  · exact areaR13RRLRLL p w left
  · exact areaR13RRLRLR p w right

def boxR13RRLRR : Box := [(11790396253380733,14148475504056880),(123799160660497704,127336279536511924),(9727076909039105,10611356628042660),(-1359848396685640,0),(12916323731298582,13185413809033969),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3229080932824645,3767261088295419)]

def ruleR13RRLRR : FullHigh.Rule := .corner [⟨⟨32700229622510336,[12, 0, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15012365299438080,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24344999115979520,[12, 0, 9, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13RRLRR : EfficientHigh.check ruleR13RRLRR boxR13RRLRR = true := by decide +kernel

theorem areaR13RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLRR boxR13RRLRR).symm.trans geometryR13RRLRR) hit

theorem areaR13RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLR 0 hit with left | right
  · exact areaR13RRLRL p w left
  · exact areaR13RRLRR p w right

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRL 1 hit with left | right
  · exact areaR13RRLL p w left
  · exact areaR13RRLR p w right

def boxR13RRR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(9727076909039105,10611356628042660),(-1359848396685640,0),(12916323731298582,13185413809033969),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(3767261088295419,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨32700229622510336,[12, 0, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15012365299438080,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24344999115979520,[12, 0, 9, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (270,26181,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR14L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(0,2152720621883097),(-2719696793371279,0),(0,4305441243766194),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨56321603014659840,[0, 9, 2, 3, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15735991023268096,[11, 4, 0, 9, 2, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (270,26493,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-4079545190056918),(0,3936131662803006),(-5439393586742557,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨28959102188449280,[0, 2, 3, 1, 11, 4]⟩,.terminal⟩,⟨⟨43098491849478656,[1, 4, 0, 9, 2, 5]⟩,.terminal⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (270,26936,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0270B022
