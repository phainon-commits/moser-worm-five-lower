import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0015B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR00L : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR00RL : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR00RLL : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(10611356628042660,12379916066049770),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit

def boxR00RLR : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR00RLRL : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,2152720621883097)]

def boxR00RLRLL : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,1076360310941548)]

def boxR00RLRLLL : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-5439393586742557,-2719696793371279),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,1076360310941548)]

def boxR00RLRLLLL : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-5439393586742557,-4079545190056918),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,1076360310941548)]

def boxR00RLRLLLLL : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-5439393586742557,-4079545190056918),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,1076360310941548)]

def ruleR00RLRLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRLLLLL : EfficientHigh.check ruleR00RLRLLLLL boxR00RLRLLLLL = true := by decide +kernel

theorem areaR00RLRLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLLLLL boxR00RLRLLLLL).symm.trans geometryR00RLRLLLLL) hit

def boxR00RLRLLLLR : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,1076360310941548)]

def ruleR00RLRLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00RLRLLLLR : EfficientHigh.check ruleR00RLRLLLLR boxR00RLRLLLLR = true := by decide +kernel

theorem areaR00RLRLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLLLLR boxR00RLRLLLLR).symm.trans geometryR00RLRLLLLR) hit

theorem areaR00RLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRLLLL 4 hit with left | right
  · exact areaR00RLRLLLLL p w left
  · exact areaR00RLRLLLLR p w right

def boxR00RLRLLLR : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-4079545190056918,-2719696793371279),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,1076360310941548)]

def boxR00RLRLLLRL : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-4079545190056918,-2719696793371279),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,1076360310941548)]

def ruleR00RLRLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRLLLRL : EfficientHigh.check ruleR00RLRLLLRL boxR00RLRLLLRL = true := by decide +kernel

theorem areaR00RLRLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLLLRL boxR00RLRLLLRL).symm.trans geometryR00RLRLLLRL) hit

def boxR00RLRLLLRR : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,1076360310941548)]

def ruleR00RLRLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00RLRLLLRR : EfficientHigh.check ruleR00RLRLLLRR boxR00RLRLLLRR = true := by decide +kernel

theorem areaR00RLRLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLLLRR boxR00RLRLLLRR).symm.trans geometryR00RLRLLLRR) hit

theorem areaR00RLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRLLLR 4 hit with left | right
  · exact areaR00RLRLLLRL p w left
  · exact areaR00RLRLLLRR p w right

theorem areaR00RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRLLL 3 hit with left | right
  · exact areaR00RLRLLLL p w left
  · exact areaR00RLRLLLR p w right

def boxR00RLRLLR : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-2719696793371279,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,1076360310941548)]

def boxR00RLRLLRL : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-2719696793371279,-1359848396685640),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,1076360310941548)]

def boxR00RLRLLRLL : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,1076360310941548)]

def ruleR00RLRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7]⟩,.terminal⟩] .done

theorem geometryR00RLRLLRLL : EfficientHigh.check ruleR00RLRLLRLL boxR00RLRLLRLL = true := by decide +kernel

theorem areaR00RLRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLLRLL boxR00RLRLLRLL).symm.trans geometryR00RLRLLRLL) hit

def boxR00RLRLLRLR : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,1076360310941548)]

def ruleR00RLRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00RLRLLRLR : EfficientHigh.check ruleR00RLRLLRLR boxR00RLRLLRLR = true := by decide +kernel

theorem areaR00RLRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLLRLR boxR00RLRLLRLR).symm.trans geometryR00RLRLLRLR) hit

theorem areaR00RLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRLLRL 4 hit with left | right
  · exact areaR00RLRLLRLL p w left
  · exact areaR00RLRLLRLR p w right

def boxR00RLRLLRR : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,1076360310941548)]

def boxR00RLRLLRRL : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-1359848396685640,0),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,1076360310941548)]

def ruleR00RLRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7]⟩,.terminal⟩] .done

theorem geometryR00RLRLLRRL : EfficientHigh.check ruleR00RLRLLRRL boxR00RLRLLRRL = true := by decide +kernel

theorem areaR00RLRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLLRRL boxR00RLRLLRRL).symm.trans geometryR00RLRLLRRL) hit

def boxR00RLRLLRRR : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-1359848396685640,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,1076360310941548)]

def ruleR00RLRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00RLRLLRRR : EfficientHigh.check ruleR00RLRLLRRR boxR00RLRLLRRR = true := by decide +kernel

theorem areaR00RLRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLLRRR boxR00RLRLLRRR).symm.trans geometryR00RLRLLRRR) hit

theorem areaR00RLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRLLRR 4 hit with left | right
  · exact areaR00RLRLLRRL p w left
  · exact areaR00RLRLLRRR p w right

theorem areaR00RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRLLR 3 hit with left | right
  · exact areaR00RLRLLRL p w left
  · exact areaR00RLRLLRR p w right

theorem areaR00RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRLL 3 hit with left | right
  · exact areaR00RLRLLL p w left
  · exact areaR00RLRLLR p w right

def boxR00RLRLR : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def boxR00RLRLRL : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(1076360310941548,1614540466412322)]

def boxR00RLRLRLL : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-5439393586742557,-2719696793371279),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(1076360310941548,1614540466412322)]

def boxR00RLRLRLLL : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(1076360310941548,1614540466412322)]

def ruleR00RLRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRLRLLL : EfficientHigh.check ruleR00RLRLRLLL boxR00RLRLRLLL = true := by decide +kernel

theorem areaR00RLRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLRLLL boxR00RLRLRLLL).symm.trans geometryR00RLRLRLLL) hit

def boxR00RLRLRLLR : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(1076360310941548,1614540466412322)]

def ruleR00RLRLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00RLRLRLLR : EfficientHigh.check ruleR00RLRLRLLR boxR00RLRLRLLR = true := by decide +kernel

theorem areaR00RLRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLRLLR boxR00RLRLRLLR).symm.trans geometryR00RLRLRLLR) hit

theorem areaR00RLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRLRLL 4 hit with left | right
  · exact areaR00RLRLRLLL p w left
  · exact areaR00RLRLRLLR p w right

def boxR00RLRLRLR : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-2719696793371279,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(1076360310941548,1614540466412322)]

def boxR00RLRLRLRL : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-2719696793371279,0),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(1076360310941548,1614540466412322)]

def ruleR00RLRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRLRLRL : EfficientHigh.check ruleR00RLRLRLRL boxR00RLRLRLRL = true := by decide +kernel

theorem areaR00RLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLRLRL boxR00RLRLRLRL).symm.trans geometryR00RLRLRLRL) hit

def boxR00RLRLRLRR : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(1076360310941548,1614540466412322)]

def ruleR00RLRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00RLRLRLRR : EfficientHigh.check ruleR00RLRLRLRR boxR00RLRLRLRR = true := by decide +kernel

theorem areaR00RLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLRLRR boxR00RLRLRLRR).symm.trans geometryR00RLRLRLRR) hit

theorem areaR00RLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRLRLR 4 hit with left | right
  · exact areaR00RLRLRLRL p w left
  · exact areaR00RLRLRLRR p w right

theorem areaR00RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRLRL 3 hit with left | right
  · exact areaR00RLRLRLL p w left
  · exact areaR00RLRLRLR p w right

def boxR00RLRLRR : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(1614540466412322,2152720621883097)]

def boxR00RLRLRRL : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-5439393586742557,-2719696793371279),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(1614540466412322,2152720621883097)]

def boxR00RLRLRRLL : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(1614540466412322,2152720621883097)]

def ruleR00RLRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00RLRLRRLL : EfficientHigh.check ruleR00RLRLRRLL boxR00RLRLRRLL = true := by decide +kernel

theorem areaR00RLRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLRRLL boxR00RLRLRRLL).symm.trans geometryR00RLRLRRLL) hit

def boxR00RLRLRRLR : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(1614540466412322,2152720621883097)]

def ruleR00RLRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00RLRLRRLR : EfficientHigh.check ruleR00RLRLRRLR boxR00RLRLRRLR = true := by decide +kernel

theorem areaR00RLRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLRRLR boxR00RLRLRRLR).symm.trans geometryR00RLRLRRLR) hit

theorem areaR00RLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRLRRL 4 hit with left | right
  · exact areaR00RLRLRRLL p w left
  · exact areaR00RLRLRRLR p w right

def boxR00RLRLRRR : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-2719696793371279,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(1614540466412322,2152720621883097)]

def boxR00RLRLRRRL : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-2719696793371279,0),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(1614540466412322,2152720621883097)]

def ruleR00RLRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR00RLRLRRRL : EfficientHigh.check ruleR00RLRLRRRL boxR00RLRLRRRL = true := by decide +kernel

theorem areaR00RLRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLRRRL boxR00RLRLRRRL).symm.trans geometryR00RLRLRRRL) hit

def boxR00RLRLRRRR : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(1614540466412322,2152720621883097)]

def ruleR00RLRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00RLRLRRRR : EfficientHigh.check ruleR00RLRLRRRR boxR00RLRLRRRR = true := by decide +kernel

theorem areaR00RLRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLRRRR boxR00RLRLRRRR).symm.trans geometryR00RLRLRRRR) hit

theorem areaR00RLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRLRRR 4 hit with left | right
  · exact areaR00RLRLRRRL p w left
  · exact areaR00RLRLRRRR p w right

theorem areaR00RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRLRR 3 hit with left | right
  · exact areaR00RLRLRRL p w left
  · exact areaR00RLRLRRR p w right

theorem areaR00RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRLR 8 hit with left | right
  · exact areaR00RLRLRL p w left
  · exact areaR00RLRLRR p w right

theorem areaR00RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRL 8 hit with left | right
  · exact areaR00RLRLL p w left
  · exact areaR00RLRLR p w right

def boxR00RLRR : Box := [(14148475504056880,16506554754733027),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def ruleR00RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00RLRR : EfficientHigh.check ruleR00RLRR boxR00RLRR = true := by decide +kernel

theorem areaR00RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRR boxR00RLRR).symm.trans geometryR00RLRR) hit

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLR 6 hit with left | right
  · exact areaR00RLRL p w left
  · exact areaR00RLRR p w right

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 0 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (15,3769,34,0) = some boxR00 := by native_decide

def boxR01 : Box := [(16506554754733027,17685594380071100),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-10878787173485114,-8402494807878462),(6996342021120065,7534522176590839),(-13370927165748526,-10878787173485114),(9742742277977889,11463463212084801),(-5439393586742557,-2410072157261735),(2152720621883097,3736975281521279)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (15,3844,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(16506554754733027,17685594380071100),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(10768673802307934,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (15,3954,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(16506554754733027,18864634005409174),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,15548809578893727),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 7, 4, 8]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (15,3954,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,10611356628042660),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-4079545190056918,-3399620991714099),(0,2152720621883097)]

def boxR04L : Box := [(9432317002704587,10611356628042660),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-4079545190056918,-3399620991714099),(0,1076360310941548)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(9432317002704587,10611356628042660),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-4079545190056918,-3399620991714099),(1076360310941548,2152720621883097)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 6, 4, 7, 8]⟩,(.cut 3 8 true (.side 11 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (15,4004,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(9015043444427960,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR05L : Box := [(9432317002704587,11790396253380733),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(9015043444427960,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR05LL : Box := [(9432317002704587,11790396253380733),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(9015043444427960,12916323731298582),(-4079545190056918,-3399620991714099),(0,2152720621883097)]

def boxR05LLL : Box := [(9432317002704587,10611356628042660),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(9015043444427960,12916323731298582),(-4079545190056918,-3399620991714099),(0,2152720621883097)]

def boxR05LLLL : Box := [(9432317002704587,10611356628042660),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(9015043444427960,10965683587863271),(-4079545190056918,-3399620991714099),(0,2152720621883097)]

def ruleR05LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 4, 7, 8]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LLLL : EfficientHigh.check ruleR05LLLL boxR05LLLL = true := by decide +kernel

theorem areaR05LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLL boxR05LLLL).symm.trans geometryR05LLLL) hit

def boxR05LLLR : Box := [(9432317002704587,10611356628042660),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10965683587863271,12916323731298582),(-4079545190056918,-3399620991714099),(0,2152720621883097)]

def boxR05LLLRL : Box := [(9432317002704587,10611356628042660),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10965683587863271,12916323731298582),(-4079545190056918,-3399620991714099),(0,1076360310941548)]

def ruleR05LLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LLLRL : EfficientHigh.check ruleR05LLLRL boxR05LLLRL = true := by decide +kernel

theorem areaR05LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRL boxR05LLLRL).symm.trans geometryR05LLLRL) hit

def boxR05LLLRR : Box := [(9432317002704587,10611356628042660),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10965683587863271,12916323731298582),(-4079545190056918,-3399620991714099),(1076360310941548,2152720621883097)]

def ruleR05LLLRR : FullHigh.Rule := .corner [⟨⟨58685358584613888,[11, 4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨13372235453314048,[11, 4, 7, 8, 2, 5, 1]⟩,.terminal⟩] .done

theorem geometryR05LLLRR : EfficientHigh.check ruleR05LLLRR boxR05LLLRR = true := by decide +kernel

theorem areaR05LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRR boxR05LLLRR).symm.trans geometryR05LLLRR) hit

theorem areaR05LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLR 8 hit with left | right
  · exact areaR05LLLRL p w left
  · exact areaR05LLLRR p w right

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLL 6 hit with left | right
  · exact areaR05LLLL p w left
  · exact areaR05LLLR p w right

def boxR05LLR : Box := [(10611356628042660,11790396253380733),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(9015043444427960,12916323731298582),(-4079545190056918,-3399620991714099),(0,2152720621883097)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 0 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(9432317002704587,11790396253380733),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(9015043444427960,12916323731298582),(-3399620991714099,-2719696793371279),(0,2152720621883097)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(11790396253380733,14148475504056880),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(9015043444427960,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (15,4004,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15945866377593101),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR06L : Box := [(9432317002704587,11790396253380733),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15945866377593101),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR06LL : Box := [(9432317002704587,11790396253380733),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15945866377593101),(-4079545190056918,-3399620991714099),(0,2152720621883097)]

def boxR06LLL : Box := [(9432317002704587,10611356628042660),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15945866377593101),(-4079545190056918,-3399620991714099),(0,2152720621883097)]

def boxR06LLLL : Box := [(9432317002704587,10611356628042660),(99039328528398163,102576447404412383),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15945866377593101),(-4079545190056918,-3399620991714099),(0,2152720621883097)]

def boxR06LLLLL : Box := [(9432317002704587,10611356628042660),(99039328528398163,102576447404412383),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15945866377593101),(-4079545190056918,-3399620991714099),(0,1076360310941548)]

def ruleR06LLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06LLLLL : EfficientHigh.check ruleR06LLLLL boxR06LLLLL = true := by decide +kernel

theorem areaR06LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLLL boxR06LLLLL).symm.trans geometryR06LLLLL) hit

def boxR06LLLLR : Box := [(9432317002704587,10611356628042660),(99039328528398163,102576447404412383),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15945866377593101),(-4079545190056918,-3399620991714099),(1076360310941548,2152720621883097)]

def boxR06LLLLRL : Box := [(9432317002704587,10611356628042660),(99039328528398163,102576447404412383),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15945866377593101),(-4079545190056918,-3739583090885509),(1076360310941548,2152720621883097)]

def boxR06LLLLRLL : Box := [(9432317002704587,10611356628042660),(99039328528398163,102576447404412383),(10611356628042660,12379916066049770),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15945866377593101),(-4079545190056918,-3739583090885509),(1076360310941548,2152720621883097)]

def ruleR06LLLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06LLLLRLL : EfficientHigh.check ruleR06LLLLRLL boxR06LLLLRLL = true := by decide +kernel

theorem areaR06LLLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLLRLL boxR06LLLLRLL).symm.trans geometryR06LLLLRLL) hit

def boxR06LLLLRLR : Box := [(9432317002704587,10611356628042660),(99039328528398163,102576447404412383),(12379916066049770,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15945866377593101),(-4079545190056918,-3739583090885509),(1076360310941548,2152720621883097)]

def ruleR06LLLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 11, 6, 4, 8, 0]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR06LLLLRLR : EfficientHigh.check ruleR06LLLLRLR boxR06LLLLRLR = true := by decide +kernel

theorem areaR06LLLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLLRLR boxR06LLLLRLR).symm.trans geometryR06LLLLRLR) hit

theorem areaR06LLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLLLRL 2 hit with left | right
  · exact areaR06LLLLRLL p w left
  · exact areaR06LLLLRLR p w right

def boxR06LLLLRR : Box := [(9432317002704587,10611356628042660),(99039328528398163,102576447404412383),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15945866377593101),(-3739583090885509,-3399620991714099),(1076360310941548,2152720621883097)]

def ruleR06LLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06LLLLRR : EfficientHigh.check ruleR06LLLLRR boxR06LLLLRR = true := by decide +kernel

theorem areaR06LLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLLRR boxR06LLLLRR).symm.trans geometryR06LLLLRR) hit

theorem areaR06LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLLLR 7 hit with left | right
  · exact areaR06LLLLRL p w left
  · exact areaR06LLLLRR p w right

theorem areaR06LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLLL 8 hit with left | right
  · exact areaR06LLLLL p w left
  · exact areaR06LLLLR p w right

def boxR06LLLR : Box := [(9432317002704587,10611356628042660),(102576447404412383,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15945866377593101),(-4079545190056918,-3399620991714099),(0,2152720621883097)]

def boxR06LLLRL : Box := [(9432317002704587,10611356628042660),(102576447404412383,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15945866377593101),(-4079545190056918,-3399620991714099),(0,1076360310941548)]

def ruleR06LLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06LLLRL : EfficientHigh.check ruleR06LLLRL boxR06LLLRL = true := by decide +kernel

theorem areaR06LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLRL boxR06LLLRL).symm.trans geometryR06LLLRL) hit

def boxR06LLLRR : Box := [(9432317002704587,10611356628042660),(102576447404412383,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15945866377593101),(-4079545190056918,-3399620991714099),(1076360310941548,2152720621883097)]

def ruleR06LLLRR : FullHigh.Rule := .corner [⟨⟨64561658105033216,[11, 4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨7495935932894720,[9, 1, 11, 6, 4, 0]⟩,.terminal⟩] .done

theorem geometryR06LLLRR : EfficientHigh.check ruleR06LLLRR boxR06LLLRR = true := by decide +kernel

theorem areaR06LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLRR boxR06LLLRR).symm.trans geometryR06LLLRR) hit

theorem areaR06LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLLR 8 hit with left | right
  · exact areaR06LLLRL p w left
  · exact areaR06LLLRR p w right

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLL 1 hit with left | right
  · exact areaR06LLLL p w left
  · exact areaR06LLLR p w right

def boxR06LLR : Box := [(10611356628042660,11790396253380733),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15945866377593101),(-4079545190056918,-3399620991714099),(0,2152720621883097)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 0 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(9432317002704587,11790396253380733),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15945866377593101),(-3399620991714099,-2719696793371279),(0,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(11790396253380733,14148475504056880),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15945866377593101),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (15,4004,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(14148475504056880,16506554754733027),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(11839963420357033,12378143575827807),(-19037877553598949,-16318180760227671),(10751234423398875,12916323731298582),(-5439393586742557,-2719696793371279),(1883630544147709,2152720621883097)]

def boxR07L : Box := [(14148475504056880,16506554754733027),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(11839963420357033,12109053498092420),(-19037877553598949,-16318180760227671),(10751234423398875,12916323731298582),(-5439393586742557,-2719696793371279),(1883630544147709,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(14148475504056880,16506554754733027),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(12109053498092420,12378143575827807),(-19037877553598949,-16318180760227671),(10751234423398875,12916323731298582),(-5439393586742557,-2719696793371279),(1883630544147709,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨50088769469659136,[0, 9, 10, 1, 4]⟩,.terminal⟩,⟨⟨1662832525893376,[0, 9, 1, 11, 4]⟩,.terminal⟩,⟨⟨20305992042375424,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (15,4229,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08L : Box := [(16506554754733027,17685594380071100),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08LL : Box := [(16506554754733027,17685594380071100),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit

def boxR08LR : Box := [(16506554754733027,17685594380071100),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 9, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(17685594380071100,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (15,4231,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(16506554754733027,18864634005409174),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09L : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09LL : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09LLL : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,11301783264886259),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09LLLL : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11301783264886259),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09LLLLL : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11301783264886259),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 5, 10, 1, 11, 6, 7, 4, 8]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR09LLLLL : EfficientHigh.check ruleR09LLLLL boxR09LLLLL = true := by decide +kernel

theorem areaR09LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLLLL boxR09LLLLL).symm.trans geometryR09LLLLL) hit

def boxR09LLLLR : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11301783264886259),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 11, 6, 7, 4, 8]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR09LLLLR : EfficientHigh.check ruleR09LLLLR boxR09LLLLR = true := by decide +kernel

theorem areaR09LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLLLR boxR09LLLLR).symm.trans geometryR09LLLLR) hit

theorem areaR09LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LLLL 6 hit with left | right
  · exact areaR09LLLLL p w left
  · exact areaR09LLLLR p w right

def boxR09LLLR : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11301783264886259),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09LLLRL : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11301783264886259),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 6, 7, 4, 8]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR09LLLRL : EfficientHigh.check ruleR09LLLRL boxR09LLLRL = true := by decide +kernel

theorem areaR09LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLLRL boxR09LLLRL).symm.trans geometryR09LLLRL) hit

def boxR09LLLRR : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11301783264886259),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 7, 4, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR09LLLRR : EfficientHigh.check ruleR09LLLRR boxR09LLLRR = true := by decide +kernel

theorem areaR09LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLLRR boxR09LLLRR).symm.trans geometryR09LLLRR) hit

theorem areaR09LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LLLR 6 hit with left | right
  · exact areaR09LLLRL p w left
  · exact areaR09LLLRR p w right

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LLL 3 hit with left | right
  · exact areaR09LLLL p w left
  · exact areaR09LLLR p w right

def boxR09LLR : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(11301783264886259,11839963420357033),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09LLRL : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(11301783264886259,11839963420357033),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09LLRLL : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(11301783264886259,11839963420357033),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 5, 10, 1, 11, 6, 7, 4, 8]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR09LLRLL : EfficientHigh.check ruleR09LLRLL boxR09LLRLL = true := by decide +kernel

theorem areaR09LLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLRLL boxR09LLRLL).symm.trans geometryR09LLRLL) hit

def boxR09LLRLR : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(11301783264886259,11839963420357033),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 11, 6, 7, 4, 8]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR09LLRLR : EfficientHigh.check ruleR09LLRLR boxR09LLRLR = true := by decide +kernel

theorem areaR09LLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLRLR boxR09LLRLR).symm.trans geometryR09LLRLR) hit

theorem areaR09LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LLRL 6 hit with left | right
  · exact areaR09LLRLL p w left
  · exact areaR09LLRLR p w right

def boxR09LLRR : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(11301783264886259,11839963420357033),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09LLRRL : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(11301783264886259,11839963420357033),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 4, 8]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done .done))) .done)

theorem geometryR09LLRRL : EfficientHigh.check ruleR09LLRRL boxR09LLRRL = true := by decide +kernel

theorem areaR09LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLRRL boxR09LLRRL).symm.trans geometryR09LLRRL) hit

def boxR09LLRRR : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(11301783264886259,11839963420357033),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 7, 4, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR09LLRRR : EfficientHigh.check ruleR09LLRRR boxR09LLRRR = true := by decide +kernel

theorem areaR09LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLRRR boxR09LLRRR).symm.trans geometryR09LLRRR) hit

theorem areaR09LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LLRR 6 hit with left | right
  · exact areaR09LLRRL p w left
  · exact areaR09LLRRR p w right

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LLR 3 hit with left | right
  · exact areaR09LLRL p w left
  · exact areaR09LLRR p w right

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 4 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(11839963420357033,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09LRL : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(11839963420357033,12378143575827807),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09LRLL : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(11839963420357033,12378143575827807),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09LRLLL : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(11839963420357033,12378143575827807),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 6, 7, 4, 8]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR09LRLLL : EfficientHigh.check ruleR09LRLLL boxR09LRLLL = true := by decide +kernel

theorem areaR09LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLLL boxR09LRLLL).symm.trans geometryR09LRLLL) hit

def boxR09LRLLR : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(11839963420357033,12378143575827807),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 7, 4, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR09LRLLR : EfficientHigh.check ruleR09LRLLR boxR09LRLLR = true := by decide +kernel

theorem areaR09LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLLR boxR09LRLLR).symm.trans geometryR09LRLLR) hit

theorem areaR09LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRLL 6 hit with left | right
  · exact areaR09LRLLL p w left
  · exact areaR09LRLLR p w right

def boxR09LRLR : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(11839963420357033,12378143575827807),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09LRLRL : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(11839963420357033,12378143575827807),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 4, 8]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09LRLRL : EfficientHigh.check ruleR09LRLRL boxR09LRLRL = true := by decide +kernel

theorem areaR09LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLRL boxR09LRLRL).symm.trans geometryR09LRLRL) hit

def boxR09LRLRR : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(11839963420357033,12378143575827807),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 7, 4, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR09LRLRR : EfficientHigh.check ruleR09LRLRR boxR09LRLRR = true := by decide +kernel

theorem areaR09LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLRR boxR09LRLRR).symm.trans geometryR09LRLRR) hit

theorem areaR09LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRLR 6 hit with left | right
  · exact areaR09LRLRL p w left
  · exact areaR09LRLRR p w right

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRL 3 hit with left | right
  · exact areaR09LRLL p w left
  · exact areaR09LRLR p w right

def boxR09LRR : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12378143575827807,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 4 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 4 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(17685594380071100,18864634005409174),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (15,4231,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,16506554754733027),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-5439393586742557,0),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,-2039772595028460),(0,2152720621883097)]

def boxR10L : Box := [(14148475504056880,16506554754733027),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,-2039772595028460),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨61495780629260544,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10561813408667392,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(14148475504056880,16506554754733027),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-2719696793371279,0),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,-2039772595028460),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (15,4268,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(11790396253380733,14148475504056880),(109650685156440823,113187804032455044),(7074237752028440,10611356628042660),(-20737688049455998,-20397725950284588),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-4759469388399738),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(11790396253380733,14148475504056880),(109650685156440823,113187804032455044),(7074237752028440,10611356628042660),(-20737688049455998,-20397725950284588),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-5099431487571148),(2152720621883097,4305441243766194)]

def boxR11LL : Box := [(11790396253380733,14148475504056880),(109650685156440823,113187804032455044),(7074237752028440,10611356628042660),(-20737688049455998,-20397725950284588),(10763603109415485,11301783264886259),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-5099431487571148),(2152720621883097,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit

def boxR11LR : Box := [(11790396253380733,14148475504056880),(109650685156440823,113187804032455044),(7074237752028440,10611356628042660),(-20737688049455998,-20397725950284588),(11301783264886259,11839963420357033),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-5099431487571148),(2152720621883097,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨59564738536156672,[2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨12492855501771264,[2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 4 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(11790396253380733,14148475504056880),(109650685156440823,113187804032455044),(7074237752028440,10611356628042660),(-20737688049455998,-20397725950284588),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5099431487571148,-4759469388399738),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨59564738536156672,[2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨12492855501771264,[2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (15,4364,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(11790396253380733,14148475504056880),(106113566280426603,109650685156440823),(7074237752028440,10611356628042660),(-20737688049455998,-20397725950284588),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(11199090384743106,12916323731298582),(-5439393586742557,-4759469388399738),(2152720621883097,4251563060128096)]

def boxR12L : Box := [(11790396253380733,14148475504056880),(106113566280426603,109650685156440823),(7074237752028440,10611356628042660),(-20737688049455998,-20397725950284588),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(11199090384743106,12916323731298582),(-5439393586742557,-5099431487571148),(2152720621883097,4251563060128096)]

def boxR12LL : Box := [(11790396253380733,14148475504056880),(106113566280426603,109650685156440823),(7074237752028440,10611356628042660),(-20737688049455998,-20397725950284588),(10763603109415485,11301783264886259),(-19037877553598949,-16318180760227671),(11199090384743106,12916323731298582),(-5439393586742557,-5099431487571148),(2152720621883097,4251563060128096)]

def boxR12LLL : Box := [(11790396253380733,14148475504056880),(106113566280426603,109650685156440823),(7074237752028440,10611356628042660),(-20737688049455998,-20567706999870293),(10763603109415485,11301783264886259),(-19037877553598949,-16318180760227671),(11199090384743106,12916323731298582),(-5439393586742557,-5099431487571148),(2152720621883097,4251563060128096)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨59564738536156672,[2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨12492855501771264,[2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit

def boxR12LLR : Box := [(11790396253380733,14148475504056880),(106113566280426603,109650685156440823),(7074237752028440,10611356628042660),(-20567706999870293,-20397725950284588),(10763603109415485,11301783264886259),(-19037877553598949,-16318180760227671),(11199090384743106,12916323731298582),(-5439393586742557,-5099431487571148),(2152720621883097,4251563060128096)]

def boxR12LLRL : Box := [(11790396253380733,14148475504056880),(106113566280426603,109650685156440823),(7074237752028440,10611356628042660),(-20567706999870293,-20397725950284588),(10763603109415485,11301783264886259),(-19037877553598949,-17678029156913310),(11199090384743106,12916323731298582),(-5439393586742557,-5099431487571148),(2152720621883097,4251563060128096)]

def ruleR12LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7, 8]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,3) (.branch (1,0) .done .done) .done)) .done)

theorem geometryR12LLRL : EfficientHigh.check ruleR12LLRL boxR12LLRL = true := by decide +kernel

theorem areaR12LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLRL boxR12LLRL).symm.trans geometryR12LLRL) hit

def boxR12LLRR : Box := [(11790396253380733,14148475504056880),(106113566280426603,109650685156440823),(7074237752028440,10611356628042660),(-20567706999870293,-20397725950284588),(10763603109415485,11301783264886259),(-17678029156913310,-16318180760227671),(11199090384743106,12916323731298582),(-5439393586742557,-5099431487571148),(2152720621883097,4251563060128096)]

def ruleR12LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LLRR : EfficientHigh.check ruleR12LLRR boxR12LLRR = true := by decide +kernel

theorem areaR12LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLRR boxR12LLRR).symm.trans geometryR12LLRR) hit

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLR 5 hit with left | right
  · exact areaR12LLRL p w left
  · exact areaR12LLRR p w right

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 3 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(11790396253380733,14148475504056880),(106113566280426603,109650685156440823),(7074237752028440,10611356628042660),(-20737688049455998,-20397725950284588),(11301783264886259,11839963420357033),(-19037877553598949,-16318180760227671),(11199090384743106,12916323731298582),(-5439393586742557,-5099431487571148),(2152720621883097,4251563060128096)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨59564738536156672,[2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨12492855501771264,[2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 4 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(11790396253380733,14148475504056880),(106113566280426603,109650685156440823),(7074237752028440,10611356628042660),(-20737688049455998,-20397725950284588),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(11199090384743106,12916323731298582),(-5099431487571148,-4759469388399738),(2152720621883097,4251563060128096)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨59564738536156672,[2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨12492855501771264,[2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (15,4364,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(8610882487532388,11740563572261415),(-8159090380113836,-5439393586742557),(14530864197710904,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (15,4428,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(9432317002704587,14148475504056880),(81353734148327062,82238013867330617),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(9432317002704587,14148475504056880),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 11 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (15,4428,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(9432317002704587,14148475504056880),(81353734148327062,82238013867330617),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(9432317002704587,14148475504056880),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(9432317002704587,14148475504056880),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit

def boxR15RR : Box := [(9432317002704587,14148475504056880),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 7, 8, 12]⟩,(.cut 3 9 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (15,4428,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0015B004
