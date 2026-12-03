import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0270B025
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR00L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RRLLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,12379916066049770),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLLL : EfficientHigh.check ruleR00RRLLL boxR00RRLLL = true := by decide +kernel

theorem areaR00RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLL boxR00RRLLL).symm.trans geometryR00RRLLL) hit

def boxR00RRLLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RRLLRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-5439393586742557,0),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR00RRLLRL : EfficientHigh.check ruleR00RRLLRL boxR00RRLLRL = true := by decide +kernel

theorem areaR00RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRL boxR00RRLLRL).symm.trans geometryR00RRLLRL) hit

def boxR00RRLLRR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-5439393586742557,0),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RRLLRRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-5439393586742557,0),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR00RRLLRRL : EfficientHigh.check ruleR00RRLLRRL boxR00RRLLRRL = true := by decide +kernel

theorem areaR00RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRRL boxR00RRLLRRL).symm.trans geometryR00RRLLRRL) hit

def boxR00RRLLRRR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-5439393586742557,0),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00RRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR00RRLLRRR : EfficientHigh.check ruleR00RRLLRRR boxR00RRLLRRR = true := by decide +kernel

theorem areaR00RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRRR boxR00RRLLRRR).symm.trans geometryR00RRLLRRR) hit

theorem areaR00RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLRR 8 hit with left | right
  · exact areaR00RRLLRRL p w left
  · exact areaR00RRLLRRR p w right

theorem areaR00RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLR 4 hit with left | right
  · exact areaR00RRLLRL p w left
  · exact areaR00RRLLRR p w right

theorem areaR00RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLL 2 hit with left | right
  · exact areaR00RRLLL p w left
  · exact areaR00RRLLR p w right

def boxR00RRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,0),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR00RRLR : EfficientHigh.check ruleR00RRLR boxR00RRLR = true := by decide +kernel

theorem areaR00RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLR boxR00RRLR).symm.trans geometryR00RRLR) hit

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRL 4 hit with left | right
  · exact areaR00RRLL p w left
  · exact areaR00RRLR p w right

def boxR00RRR : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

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

theorem source_R00 : stationaryView.lookup (270,27131,43,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(2217663249085720,5835295302209502),(-21757574346970227,-16318180760227671),(8610882487532388,10441947377117401),(-5439393586742557,0),(0,2152720621883097)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (270,27520,8,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,2152720621883097)]

def boxR02L : Box := [(14148475504056880,16506554754733027),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,2152720621883097)]

def boxR02LL : Box := [(14148475504056880,16506554754733027),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit

def boxR02LR : Box := [(14148475504056880,16506554754733027),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨30102164085723648,[1, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨25367331681883392,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11141869938017536,[9, 2, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5446228332303360,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (270,27520,16,0) = some boxR02 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0270B025
