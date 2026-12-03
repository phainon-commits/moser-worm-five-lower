import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0366B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(8610882487532388,15525003911551417),(0,5439393586742556),(1524720675444045,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR00L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(0,5439393586742556),(8610882487532388,15525003911551417),(0,5439393586742556),(1524720675444045,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,15525003911551417),(0,5439393586742556),(1524720675444045,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(8610882487532388,15525003911551417),(0,5439393586742556),(1524720675444045,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,15525003911551417),(0,5439393586742556),(1524720675444045,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,15525003911551417),(0,5439393586742556),(1524720675444045,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,15525003911551417),(0,5439393586742556),(1524720675444045,5067801581488216),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLL : EfficientHigh.check ruleR00RRLL boxR00RRLL = true := by decide +kernel

theorem areaR00RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLL boxR00RRLL).symm.trans geometryR00RRLL) hit

def boxR00RRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,15525003911551417),(0,5439393586742556),(5067801581488216,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RRLRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,12379916066049770),(0,5439393586742556),(8610882487532388,15525003911551417),(0,5439393586742556),(5067801581488216,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLRL : EfficientHigh.check ruleR00RRLRL boxR00RRLRL = true := by decide +kernel

theorem areaR00RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLRL boxR00RRLRL).symm.trans geometryR00RRLRL) hit

def boxR00RRLRR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,15525003911551417),(0,5439393586742556),(5067801581488216,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RRLRRL : Box := [(14148475504056880,15327515129394953),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,15525003911551417),(0,5439393586742556),(5067801581488216,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RRLRRLL : Box := [(14148475504056880,15327515129394953),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,15525003911551417),(0,5439393586742556),(5067801581488216,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RRLRRLLL : Box := [(14148475504056880,15327515129394953),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,12067943199541902),(0,5439393586742556),(5067801581488216,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RRLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (1,3) (.branch (0,1) .done .done) .done)

theorem geometryR00RRLRRLLL : EfficientHigh.check ruleR00RRLRRLLL boxR00RRLRRLLL = true := by decide +kernel

theorem areaR00RRLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLRRLLL boxR00RRLRRLLL).symm.trans geometryR00RRLRRLLL) hit

def boxR00RRLRRLLR : Box := [(14148475504056880,15327515129394953),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(0,5439393586742556),(12067943199541902,15525003911551417),(0,5439393586742556),(5067801581488216,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RRLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR00RRLRRLLR : EfficientHigh.check ruleR00RRLRRLLR boxR00RRLRRLLR = true := by decide +kernel

theorem areaR00RRLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLRRLLR boxR00RRLRRLLR).symm.trans geometryR00RRLRRLLR) hit

theorem areaR00RRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLRRLL 4 hit with left | right
  · exact areaR00RRLRRLLL p w left
  · exact areaR00RRLRRLLR p w right

def boxR00RRLRRLR : Box := [(14148475504056880,15327515129394953),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,15525003911551417),(0,5439393586742556),(5067801581488216,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00RRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,3) (.branch (2,0) (.branch (0,0) .done .done) .done) .done)) .done)

theorem geometryR00RRLRRLR : EfficientHigh.check ruleR00RRLRRLR boxR00RRLRRLR = true := by decide +kernel

theorem areaR00RRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLRRLR boxR00RRLRRLR).symm.trans geometryR00RRLRRLR) hit

theorem areaR00RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLRRL 8 hit with left | right
  · exact areaR00RRLRRLL p w left
  · exact areaR00RRLRRLR p w right

def boxR00RRLRRR : Box := [(15327515129394953,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,15525003911551417),(0,5439393586742556),(5067801581488216,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLRRR : EfficientHigh.check ruleR00RRLRRR boxR00RRLRRR = true := by decide +kernel

theorem areaR00RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLRRR boxR00RRLRRR).symm.trans geometryR00RRLRRR) hit

theorem areaR00RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLRR 0 hit with left | right
  · exact areaR00RRLRRL p w left
  · exact areaR00RRLRRR p w right

theorem areaR00RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLR 2 hit with left | right
  · exact areaR00RRLRL p w left
  · exact areaR00RRLRR p w right

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRL 6 hit with left | right
  · exact areaR00RRLL p w left
  · exact areaR00RRLR p w right

def boxR00RRR : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,15525003911551417),(0,5439393586742556),(1524720675444045,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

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

theorem source_R00 : stationaryView.lookup (366,8465,15,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,15525150909043254),(5439393586742556,10878787173485113),(668351478524350,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 6, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (366,8465,17,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR02L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RRLLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,12379916066049770),(0,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02RRLLL : EfficientHigh.check ruleR02RRLLL boxR02RRLLL = true := by decide +kernel

theorem areaR02RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLLL boxR02RRLLL).symm.trans geometryR02RRLLL) hit

def boxR02RRLLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RRLLRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02RRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)

theorem geometryR02RRLLRL : EfficientHigh.check ruleR02RRLLRL boxR02RRLLRL = true := by decide +kernel

theorem areaR02RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLLRL boxR02RRLLRL).symm.trans geometryR02RRLLRL) hit

def boxR02RRLLRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(0,5439393586742556),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RRLLRRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(0,5439393586742556),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def boxR02RRLLRRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(0,5439393586742556),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02RRLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02RRLLRRLL : EfficientHigh.check ruleR02RRLLRRLL boxR02RRLLRRLL = true := by decide +kernel

theorem areaR02RRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLLRRLL boxR02RRLLRRLL).symm.trans geometryR02RRLLRRLL) hit

def boxR02RRLLRRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(0,5439393586742556),(10763603109415485,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02RRLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR02RRLLRRLR : EfficientHigh.check ruleR02RRLLRRLR boxR02RRLLRRLR = true := by decide +kernel

theorem areaR02RRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLLRRLR boxR02RRLLRRLR).symm.trans geometryR02RRLLRRLR) hit

theorem areaR02RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRLLRRL 6 hit with left | right
  · exact areaR02RRLLRRLL p w left
  · exact areaR02RRLLRRLR p w right

def boxR02RRLLRRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(0,5439393586742556),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02RRLLRRR : EfficientHigh.check ruleR02RRLLRRR boxR02RRLLRRR = true := by decide +kernel

theorem areaR02RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLLRRR boxR02RRLLRRR).symm.trans geometryR02RRLLRRR) hit

theorem areaR02RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRLLRR 8 hit with left | right
  · exact areaR02RRLLRRL p w left
  · exact areaR02RRLLRRR p w right

theorem areaR02RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRLLR 4 hit with left | right
  · exact areaR02RRLLRL p w left
  · exact areaR02RRLLRR p w right

theorem areaR02RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRLL 2 hit with left | right
  · exact areaR02RRLLL p w left
  · exact areaR02RRLLR p w right

def boxR02RRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,5439393586742556),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RRLRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,12379916066049770),(0,5439393586742556),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02RRLRL : EfficientHigh.check ruleR02RRLRL boxR02RRLRL = true := by decide +kernel

theorem areaR02RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLRL boxR02RRLRL).symm.trans geometryR02RRLRL) hit

def boxR02RRLRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(0,5439393586742556),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02RRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02RRLRR : EfficientHigh.check ruleR02RRLRR boxR02RRLRR = true := by decide +kernel

theorem areaR02RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLRR boxR02RRLRR).symm.trans geometryR02RRLRR) hit

theorem areaR02RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRLR 2 hit with left | right
  · exact areaR02RRLRL p w left
  · exact areaR02RRLRR p w right

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRL 4 hit with left | right
  · exact areaR02RRLL p w left
  · exact areaR02RRLR p w right

def boxR02RRR : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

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

theorem source_R02 : stationaryView.lookup (366,8465,18,0) = some boxR02 := by native_decide

def boxR03 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(8610882487532388,14715805056840831),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR03L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(0,5439393586742556),(8610882487532388,14715805056840831),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,14715805056840831),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (366,8465,19,0) = some boxR03 := by native_decide

def boxR04 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR04L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RRLLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,12379916066049770),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04RRLLL : EfficientHigh.check ruleR04RRLLL boxR04RRLLL = true := by decide +kernel

theorem areaR04RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLL boxR04RRLLL).symm.trans geometryR04RRLLL) hit

def boxR04RRLLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RRLLRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RRLLRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04RRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLLRLL : EfficientHigh.check ruleR04RRLLRLL boxR04RRLLRLL = true := by decide +kernel

theorem areaR04RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLRLL boxR04RRLLRLL).symm.trans geometryR04RRLLRLL) hit

def boxR04RRLLRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RRLLRLRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RRLLRLRLL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RRLLRLRLLL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,13264195785053325),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04RRLLRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04RRLLRLRLLL : EfficientHigh.check ruleR04RRLLRLRLLL boxR04RRLLRLRLLL = true := by decide +kernel

theorem areaR04RRLLRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLRLRLLL boxR04RRLLRLRLLL).symm.trans geometryR04RRLLRLRLLL) hit

def boxR04RRLLRLRLLR : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(13264195785053325,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04RRLLRLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,0) (.branch (2,1) .done .done) .done) .done))) .done)

theorem geometryR04RRLLRLRLLR : EfficientHigh.check ruleR04RRLLRLRLLR boxR04RRLLRLRLLR = true := by decide +kernel

theorem areaR04RRLLRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLRLRLLR boxR04RRLLRLRLLR).symm.trans geometryR04RRLLRLRLLR) hit

theorem areaR04RRLLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLLRLRLL 2 hit with left | right
  · exact areaR04RRLLRLRLLL p w left
  · exact areaR04RRLLRLRLLR p w right

def boxR04RRLLRLRLR : Box := [(15327515129394953,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04RRLLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04RRLLRLRLR : EfficientHigh.check ruleR04RRLLRLRLR boxR04RRLLRLRLR = true := by decide +kernel

theorem areaR04RRLLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLRLRLR boxR04RRLLRLRLR).symm.trans geometryR04RRLLRLRLR) hit

theorem areaR04RRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLLRLRL 0 hit with left | right
  · exact areaR04RRLLRLRLL p w left
  · exact areaR04RRLLRLRLR p w right

def boxR04RRLLRLRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04RRLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RRLLRLRR : EfficientHigh.check ruleR04RRLLRLRR boxR04RRLLRLRR = true := by decide +kernel

theorem areaR04RRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLRLRR boxR04RRLLRLRR).symm.trans geometryR04RRLLRLRR) hit

theorem areaR04RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLLRLR 6 hit with left | right
  · exact areaR04RRLLRLRL p w left
  · exact areaR04RRLLRLRR p w right

theorem areaR04RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLLRL 8 hit with left | right
  · exact areaR04RRLLRLL p w left
  · exact areaR04RRLLRLR p w right

def boxR04RRLLRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RRLLRRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def boxR04RRLLRRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04RRLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RRLLRRLL : EfficientHigh.check ruleR04RRLLRRLL boxR04RRLLRRLL = true := by decide +kernel

theorem areaR04RRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLRRLL boxR04RRLLRRLL).symm.trans geometryR04RRLLRRLL) hit

def boxR04RRLLRRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04RRLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RRLLRRLR : EfficientHigh.check ruleR04RRLLRRLR boxR04RRLLRRLR = true := by decide +kernel

theorem areaR04RRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLRRLR boxR04RRLLRRLR).symm.trans geometryR04RRLLRRLR) hit

theorem areaR04RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLLRRL 6 hit with left | right
  · exact areaR04RRLLRRLL p w left
  · exact areaR04RRLLRRLR p w right

def boxR04RRLLRRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RRLLRRRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RRLLRRRLL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RRLLRRRLLL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,13264195785053325),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04RRLLRRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04RRLLRRRLLL : EfficientHigh.check ruleR04RRLLRRRLLL boxR04RRLLRRRLLL = true := by decide +kernel

theorem areaR04RRLLRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLRRRLLL boxR04RRLLRRRLLL).symm.trans geometryR04RRLLRRRLLL) hit

def boxR04RRLLRRRLLR : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(13264195785053325,14148475504056880),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RRLLRRRLLRL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(13264195785053325,14148475504056880),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR04RRLLRRRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RRLLRRRLLRL : EfficientHigh.check ruleR04RRLLRRRLLRL boxR04RRLLRRRLLRL = true := by decide +kernel

theorem areaR04RRLLRRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLRRRLLRL boxR04RRLLRRRLLRL).symm.trans geometryR04RRLLRRRLLRL) hit

def boxR04RRLLRRRLLRR : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(13264195785053325,14148475504056880),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def ruleR04RRLLRRRLLRR : FullHigh.Rule := .corner [⟨⟨52105417531970304,[11, 4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨10386918570198016,[11, 4, 7, 0, 9, 2, 1]⟩,.terminal⟩,⟨⟨9565257935759616,[11, 4, 0, 9, 2, 5, 1]⟩,.terminal⟩] .done

theorem geometryR04RRLLRRRLLRR : EfficientHigh.check ruleR04RRLLRRRLLRR boxR04RRLLRRRLLRR = true := by decide +kernel

theorem areaR04RRLLRRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRRRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLRRRLLRR boxR04RRLLRRRLLRR).symm.trans geometryR04RRLLRRRLLRR) hit

theorem areaR04RRLLRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLLRRRLLR 8 hit with left | right
  · exact areaR04RRLLRRRLLRL p w left
  · exact areaR04RRLLRRRLLRR p w right

theorem areaR04RRLLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLLRRRLL 2 hit with left | right
  · exact areaR04RRLLRRRLLL p w left
  · exact areaR04RRLLRRRLLR p w right

def boxR04RRLLRRRLR : Box := [(15327515129394953,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04RRLLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04RRLLRRRLR : EfficientHigh.check ruleR04RRLLRRRLR boxR04RRLLRRRLR = true := by decide +kernel

theorem areaR04RRLLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLRRRLR boxR04RRLLRRRLR).symm.trans geometryR04RRLLRRRLR) hit

theorem areaR04RRLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLLRRRL 0 hit with left | right
  · exact areaR04RRLLRRRLL p w left
  · exact areaR04RRLLRRRLR p w right

def boxR04RRLLRRRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04RRLLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RRLLRRRR : EfficientHigh.check ruleR04RRLLRRRR boxR04RRLLRRRR = true := by decide +kernel

theorem areaR04RRLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLRRRR boxR04RRLLRRRR).symm.trans geometryR04RRLLRRRR) hit

theorem areaR04RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLLRRR 6 hit with left | right
  · exact areaR04RRLLRRRL p w left
  · exact areaR04RRLLRRRR p w right

theorem areaR04RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLLRR 8 hit with left | right
  · exact areaR04RRLLRRL p w left
  · exact areaR04RRLLRRR p w right

theorem areaR04RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLLR 4 hit with left | right
  · exact areaR04RRLLRL p w left
  · exact areaR04RRLLRR p w right

theorem areaR04RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLL 2 hit with left | right
  · exact areaR04RRLLL p w left
  · exact areaR04RRLLR p w right

def boxR04RRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RRLRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,12379916066049770),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04RRLRL : EfficientHigh.check ruleR04RRLRL boxR04RRLRL = true := by decide +kernel

theorem areaR04RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRL boxR04RRLRL).symm.trans geometryR04RRLRL) hit

def boxR04RRLRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04RRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRR : EfficientHigh.check ruleR04RRLRR boxR04RRLRR = true := by decide +kernel

theorem areaR04RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRR boxR04RRLRR).symm.trans geometryR04RRLRR) hit

theorem areaR04RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLR 2 hit with left | right
  · exact areaR04RRLRL p w left
  · exact areaR04RRLRR p w right

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRL 4 hit with left | right
  · exact areaR04RRLL p w left
  · exact areaR04RRLR p w right

def boxR04RRR : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 0 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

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

theorem source_R04 : stationaryView.lookup (366,8465,20,0) = some boxR04 := by native_decide

def boxR05 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,16662152008823362),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR05L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(5439393586742556,10878787173485113),(8610882487532388,16662152008823362),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,16662152008823362),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,16662152008823362),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,16662152008823362),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,16662152008823362),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,16662152008823362),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RRLLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,12379916066049770),(5439393586742556,10878787173485113),(8610882487532388,16662152008823362),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05RRLLL : EfficientHigh.check ruleR05RRLLL boxR05RRLLL = true := by decide +kernel

theorem areaR05RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLLL boxR05RRLLL).symm.trans geometryR05RRLLL) hit

def boxR05RRLLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,16662152008823362),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RRLLRL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,16662152008823362),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RRLLRLL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,16662152008823362),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def boxR05RRLLRLLL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12636517248177875),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def boxR05RRLLRLLLL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,13264195785053325),(5439393586742556,10878787173485113),(8610882487532388,12636517248177875),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05RRLLRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05RRLLRLLLL : EfficientHigh.check ruleR05RRLLRLLLL boxR05RRLLRLLLL = true := by decide +kernel

theorem areaR05RRLLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLLRLLLL boxR05RRLLRLLLL).symm.trans geometryR05RRLLRLLLL) hit

def boxR05RRLLRLLLR : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(13264195785053325,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12636517248177875),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def boxR05RRLLRLLLRL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(13264195785053325,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12636517248177875),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,1076360310941548)]

def ruleR05RRLLRLLLRL : FullHigh.Rule := .corner [⟨⟨49032242835654400,[0, 9, 1, 6, 4]⟩,.terminal⟩,⟨⟨23025351202273536,[0, 9, 5, 1, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,0) (.branch (0,0) .done (.branch (2,1) .done (.branch (1,3) .done .done))) .done) .done)

theorem geometryR05RRLLRLLLRL : EfficientHigh.check ruleR05RRLLRLLLRL boxR05RRLLRLLLRL = true := by decide +kernel

theorem areaR05RRLLRLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLRLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLLRLLLRL boxR05RRLLRLLLRL).symm.trans geometryR05RRLLRLLLRL) hit

def boxR05RRLLRLLLRR : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(13264195785053325,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12636517248177875),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR05RRLLRLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RRLLRLLLRR : EfficientHigh.check ruleR05RRLLRLLLRR boxR05RRLLRLLLRR = true := by decide +kernel

theorem areaR05RRLLRLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLRLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLLRLLLRR boxR05RRLLRLLLRR).symm.trans geometryR05RRLLRLLLRR) hit

theorem areaR05RRLLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLRLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRLLRLLLR 8 hit with left | right
  · exact areaR05RRLLRLLLRL p w left
  · exact areaR05RRLLRLLLRR p w right

theorem areaR05RRLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRLLRLLL 2 hit with left | right
  · exact areaR05RRLLRLLLL p w left
  · exact areaR05RRLLRLLLR p w right

def boxR05RRLLRLLR : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(12636517248177875,16662152008823362),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05RRLLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05RRLLRLLR : EfficientHigh.check ruleR05RRLLRLLR boxR05RRLLRLLR = true := by decide +kernel

theorem areaR05RRLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLLRLLR boxR05RRLLRLLR).symm.trans geometryR05RRLLRLLR) hit

theorem areaR05RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRLLRLL 4 hit with left | right
  · exact areaR05RRLLRLLL p w left
  · exact areaR05RRLLRLLR p w right

def boxR05RRLLRLR : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,16662152008823362),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RRLLRLRL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12636517248177875),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RRLLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done)

theorem geometryR05RRLLRLRL : EfficientHigh.check ruleR05RRLLRLRL boxR05RRLLRLRL = true := by decide +kernel

theorem areaR05RRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLLRLRL boxR05RRLLRLRL).symm.trans geometryR05RRLLRLRL) hit

def boxR05RRLLRLRR : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(12636517248177875,16662152008823362),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RRLLRLRRL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,13264195785053325),(5439393586742556,10878787173485113),(12636517248177875,16662152008823362),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RRLLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05RRLLRLRRL : EfficientHigh.check ruleR05RRLLRLRRL boxR05RRLLRLRRL = true := by decide +kernel

theorem areaR05RRLLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLLRLRRL boxR05RRLLRLRRL).symm.trans geometryR05RRLLRLRRL) hit

def boxR05RRLLRLRRR : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(13264195785053325,14148475504056880),(5439393586742556,10878787173485113),(12636517248177875,16662152008823362),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RRLLRLRRR : FullHigh.Rule := .corner [⟨⟨49032242835654400,[0, 9, 1, 6, 4]⟩,.terminal⟩,⟨⟨23025351202273536,[0, 9, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RRLLRLRRR : EfficientHigh.check ruleR05RRLLRLRRR boxR05RRLLRLRRR = true := by decide +kernel

theorem areaR05RRLLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLLRLRRR boxR05RRLLRLRRR).symm.trans geometryR05RRLLRLRRR) hit

theorem areaR05RRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRLLRLRR 2 hit with left | right
  · exact areaR05RRLLRLRRL p w left
  · exact areaR05RRLLRLRRR p w right

theorem areaR05RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRLLRLR 4 hit with left | right
  · exact areaR05RRLLRLRL p w left
  · exact areaR05RRLLRLRR p w right

theorem areaR05RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRLLRL 8 hit with left | right
  · exact areaR05RRLLRLL p w left
  · exact areaR05RRLLRLR p w right

def boxR05RRLLRR : Box := [(15327515129394953,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,16662152008823362),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05RRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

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

def boxR05RRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,16662152008823362),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (0,1) (.branch (2,3) (.branch (1,3) .done .done) .done) .done)) .done)

theorem geometryR05RRLR : EfficientHigh.check ruleR05RRLR boxR05RRLR = true := by decide +kernel

theorem areaR05RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLR boxR05RRLR).symm.trans geometryR05RRLR) hit

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRL 6 hit with left | right
  · exact areaR05RRLL p w left
  · exact areaR05RRLR p w right

def boxR05RRR : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,16662152008823362),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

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

theorem source_R05 : stationaryView.lookup (366,8465,21,0) = some boxR05 := by native_decide

def boxR06 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR06L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RRLLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,12379916066049770),(0,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLLL : EfficientHigh.check ruleR06RRLLL boxR06RRLLL = true := by decide +kernel

theorem areaR06RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLL boxR06RRLLL).symm.trans geometryR06RRLLL) hit

def boxR06RRLLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RRLLRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR06RRLLRL : EfficientHigh.check ruleR06RRLLRL boxR06RRLLRL = true := by decide +kernel

theorem areaR06RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRL boxR06RRLLRL).symm.trans geometryR06RRLLRL) hit

def boxR06RRLLRR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(0,5439393586742556),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RRLLRRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(0,5439393586742556),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def boxR06RRLLRRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(0,5439393586742556),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06RRLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RRLLRRLL : EfficientHigh.check ruleR06RRLLRRLL boxR06RRLLRRLL = true := by decide +kernel

theorem areaR06RRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRRLL boxR06RRLLRRLL).symm.trans geometryR06RRLLRRLL) hit

def boxR06RRLLRRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(0,5439393586742556),(10763603109415485,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06RRLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR06RRLLRRLR : EfficientHigh.check ruleR06RRLLRRLR boxR06RRLLRRLR = true := by decide +kernel

theorem areaR06RRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRRLR boxR06RRLLRRLR).symm.trans geometryR06RRLLRRLR) hit

theorem areaR06RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLRRL 6 hit with left | right
  · exact areaR06RRLLRRLL p w left
  · exact areaR06RRLLRRLR p w right

def boxR06RRLLRRR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(0,5439393586742556),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06RRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RRLLRRR : EfficientHigh.check ruleR06RRLLRRR boxR06RRLLRRR = true := by decide +kernel

theorem areaR06RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRRR boxR06RRLLRRR).symm.trans geometryR06RRLLRRR) hit

theorem areaR06RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLRR 8 hit with left | right
  · exact areaR06RRLLRRL p w left
  · exact areaR06RRLLRRR p w right

theorem areaR06RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLR 4 hit with left | right
  · exact areaR06RRLLRL p w left
  · exact areaR06RRLLRR p w right

theorem areaR06RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLL 2 hit with left | right
  · exact areaR06RRLLL p w left
  · exact areaR06RRLLR p w right

def boxR06RRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(0,5439393586742556),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RRLRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,12379916066049770),(0,5439393586742556),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLRL : EfficientHigh.check ruleR06RRLRL boxR06RRLRL = true := by decide +kernel

theorem areaR06RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLRL boxR06RRLRL).symm.trans geometryR06RRLRL) hit

def boxR06RRLRR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(0,5439393586742556),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RRLRR : EfficientHigh.check ruleR06RRLRR boxR06RRLRR = true := by decide +kernel

theorem areaR06RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLRR boxR06RRLRR).symm.trans geometryR06RRLRR) hit

theorem areaR06RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLR 2 hit with left | right
  · exact areaR06RRLRL p w left
  · exact areaR06RRLRR p w right

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRL 4 hit with left | right
  · exact areaR06RRLL p w left
  · exact areaR06RRLR p w right

def boxR06RRR : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 0 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (366,8465,22,0) = some boxR06 := by native_decide

def boxR07 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(8610882487532388,14904753759351145),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR07L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(0,5439393586742556),(8610882487532388,14904753759351145),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,14904753759351145),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨57665570508357376,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨14392023529570560,[0, 1, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (366,8465,23,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(6215881176063685,10878787173485113),(8610882487532388,11158893055909049),(10878787173485113,16318180760227669),(8610882487532388,14304339621637633),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (366,8465,26,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨69688899186159104,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨2368694851768832,[0, 9, 8, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (366,8469,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR10L : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-2719696793371279,-2039772595028460),(3229080932824645,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨54645858886024704,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨15841509146471168,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨1570226005432064,[0, 9, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-2039772595028460,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (366,8766,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(11790396253380733,14148475504056880),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨24030988954618112,[0, 8, 5, 1, 6, 4, 12]⟩,.terminal⟩,⟨⟨48026605083309824,[12, 0, 9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (366,9047,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(11839963420357033,12378143575827807),(5439393586742556,8159090380113834),(9353176586754699,12916323731298582),(-1359848396685640,0),(1883630544147709,2152720621883097)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(11839963420357033,12109053498092420),(5439393586742556,8159090380113834),(9353176586754699,12916323731298582),(-1359848396685640,0),(1883630544147709,2152720621883097)]

def boxR12LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(11839963420357033,12109053498092420),(5439393586742556,8159090380113834),(9353176586754699,12916323731298582),(-1359848396685640,0),(1883630544147709,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit

def boxR12LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(11839963420357033,12109053498092420),(5439393586742556,8159090380113834),(9353176586754699,12916323731298582),(-1359848396685640,0),(1883630544147709,2152720621883097)]

def boxR12LRL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(0,3537118876014220),(10878787173485113,13598483966856391),(11839963420357033,12109053498092420),(5439393586742556,8159090380113834),(9353176586754699,12916323731298582),(-1359848396685640,0),(1883630544147709,2152720621883097)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit

def boxR12LRR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(11839963420357033,12109053498092420),(5439393586742556,8159090380113834),(9353176586754699,12916323731298582),(-1359848396685640,0),(1883630544147709,2152720621883097)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 0 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(12109053498092420,12378143575827807),(5439393586742556,8159090380113834),(9353176586754699,12916323731298582),(-1359848396685640,0),(1883630544147709,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (366,9231,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨64231803883665408,[2, 1, 6, 4, 7, 12, 9]⟩,.terminal⟩,⟨⟨7825790154262528,[2, 1, 6, 4, 7, 12, 0]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done (.branch (0,3) (.branch (1,0) (.branch (1,3) .done (.branch (2,3) (.branch (0,0) .done .done) .done)) .done) .done))) .done)

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (366,9433,6,0) = some boxR13 := by native_decide

def boxR14 : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14L : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14LL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14LLL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(10763603109415485,11301783264886259),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14LLLL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(10763603109415485,11301783264886259),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14LLLLL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11301783264886259),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14LLLLLL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11301783264886259),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14LLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14LLLLLL : EfficientHigh.check ruleR14LLLLLL boxR14LLLLLL = true := by decide +kernel

theorem areaR14LLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLLLLL boxR14LLLLLL).symm.trans geometryR14LLLLLL) hit

def boxR14LLLLLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11301783264886259),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14LLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LLLLLR : EfficientHigh.check ruleR14LLLLLR boxR14LLLLLR = true := by decide +kernel

theorem areaR14LLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLLLLR boxR14LLLLLR).symm.trans geometryR14LLLLLR) hit

theorem areaR14LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LLLLL 6 hit with left | right
  · exact areaR14LLLLLL p w left
  · exact areaR14LLLLLR p w right

def boxR14LLLLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(10763603109415485,11301783264886259),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14LLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14LLLLR : EfficientHigh.check ruleR14LLLLR boxR14LLLLR = true := by decide +kernel

theorem areaR14LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLLLR boxR14LLLLR).symm.trans geometryR14LLLLR) hit

theorem areaR14LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LLLL 3 hit with left | right
  · exact areaR14LLLLL p w left
  · exact areaR14LLLLR p w right

def boxR14LLLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(10763603109415485,11301783264886259),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LLLR : EfficientHigh.check ruleR14LLLR boxR14LLLR = true := by decide +kernel

theorem areaR14LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLLR boxR14LLLR).symm.trans geometryR14LLLR) hit

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LLL 5 hit with left | right
  · exact areaR14LLLL p w left
  · exact areaR14LLLR p w right

def boxR14LLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(11301783264886259,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14LLRL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(11301783264886259,11839963420357033),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14LLRLL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(11301783264886259,11839963420357033),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14LLRLLL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(11301783264886259,11839963420357033),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14LLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14LLRLLL : EfficientHigh.check ruleR14LLRLLL boxR14LLRLLL = true := by decide +kernel

theorem areaR14LLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLRLLL boxR14LLRLLL).symm.trans geometryR14LLRLLL) hit

def boxR14LLRLLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(11301783264886259,11839963420357033),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14LLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14LLRLLR : EfficientHigh.check ruleR14LLRLLR boxR14LLRLLR = true := by decide +kernel

theorem areaR14LLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLRLLR boxR14LLRLLR).symm.trans geometryR14LLRLLR) hit

theorem areaR14LLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LLRLL 6 hit with left | right
  · exact areaR14LLRLLL p w left
  · exact areaR14LLRLLR p w right

def boxR14LLRLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(11301783264886259,11839963420357033),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14LLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14LLRLR : EfficientHigh.check ruleR14LLRLR boxR14LLRLR = true := by decide +kernel

theorem areaR14LLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLRLR boxR14LLRLR).symm.trans geometryR14LLRLR) hit

theorem areaR14LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LLRL 3 hit with left | right
  · exact areaR14LLRLL p w left
  · exact areaR14LLRLR p w right

def boxR14LLRR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(11301783264886259,11839963420357033),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR14LLRR : EfficientHigh.check ruleR14LLRR boxR14LLRR = true := by decide +kernel

theorem areaR14LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLRR boxR14LLRR).symm.trans geometryR14LLRR) hit

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LLR 5 hit with left | right
  · exact areaR14LLRL p w left
  · exact areaR14LLRR p w right

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 4 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 4 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(17685594380071100,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (366,9440,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR15L : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR15LL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR15LLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(10763603109415485,11301783264886259),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR15LLLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(10763603109415485,11301783264886259),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR15LLLLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11301783264886259),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15LLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR15LLLLL : EfficientHigh.check ruleR15LLLLL boxR15LLLLL = true := by decide +kernel

theorem areaR15LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLLL boxR15LLLLL).symm.trans geometryR15LLLLL) hit

def boxR15LLLLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(10763603109415485,11301783264886259),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15LLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15LLLLR : EfficientHigh.check ruleR15LLLLR boxR15LLLLR = true := by decide +kernel

theorem areaR15LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLLR boxR15LLLLR).symm.trans geometryR15LLLLR) hit

theorem areaR15LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLLL 3 hit with left | right
  · exact areaR15LLLLL p w left
  · exact areaR15LLLLR p w right

def boxR15LLLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(10763603109415485,11301783264886259),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LLLR : EfficientHigh.check ruleR15LLLR boxR15LLLR = true := by decide +kernel

theorem areaR15LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLR boxR15LLLR).symm.trans geometryR15LLLR) hit

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLL 5 hit with left | right
  · exact areaR15LLLL p w left
  · exact areaR15LLLR p w right

def boxR15LLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(11301783264886259,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 3, 6, 4, 12]⟩,(.cut 4 8 true (.side 3 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (2,0) .done (.branch (2,1) (.branch (0,0) .done .done) .done)) .done)

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 4 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR15LRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(11839963420357033,12378143575827807),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR15LRLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(11839963420357033,12378143575827807),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR15LRLLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(11839963420357033,12378143575827807),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR15LRLLLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(11839963420357033,12378143575827807),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15LRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done (.branch (2,3) .done .done)))

theorem geometryR15LRLLLL : EfficientHigh.check ruleR15LRLLLL boxR15LRLLLL = true := by decide +kernel

theorem areaR15LRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLLLL boxR15LRLLLL).symm.trans geometryR15LRLLLL) hit

def boxR15LRLLLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(11839963420357033,12378143575827807),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15LRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15LRLLLR : EfficientHigh.check ruleR15LRLLLR boxR15LRLLLR = true := by decide +kernel

theorem areaR15LRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLLLR boxR15LRLLLR).symm.trans geometryR15LRLLLR) hit

theorem areaR15LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRLLL 6 hit with left | right
  · exact areaR15LRLLLL p w left
  · exact areaR15LRLLLR p w right

def boxR15LRLLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(11839963420357033,12378143575827807),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR15LRLLRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(11839963420357033,12378143575827807),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15LRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15LRLLRL : EfficientHigh.check ruleR15LRLLRL boxR15LRLLRL = true := by decide +kernel

theorem areaR15LRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLLRL boxR15LRLLRL).symm.trans geometryR15LRLLRL) hit

def boxR15LRLLRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(11839963420357033,12378143575827807),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15LRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15LRLLRR : EfficientHigh.check ruleR15LRLLRR boxR15LRLLRR = true := by decide +kernel

theorem areaR15LRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLLRR boxR15LRLLRR).symm.trans geometryR15LRLLRR) hit

theorem areaR15LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRLLR 6 hit with left | right
  · exact areaR15LRLLRL p w left
  · exact areaR15LRLLRR p w right

theorem areaR15LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRLL 3 hit with left | right
  · exact areaR15LRLLL p w left
  · exact areaR15LRLLR p w right

def boxR15LRLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(11839963420357033,12378143575827807),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15LRLR : EfficientHigh.check ruleR15LRLR boxR15LRLR = true := by decide +kernel

theorem areaR15LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLR boxR15LRLR).symm.trans geometryR15LRLR) hit

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRL 5 hit with left | right
  · exact areaR15LRLL p w left
  · exact areaR15LRLR p w right

def boxR15LRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12378143575827807,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR15LRRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12378143575827807,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR15LRRLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(12378143575827807,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR15LRRLLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(12378143575827807,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15LRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LRRLLL : EfficientHigh.check ruleR15LRRLLL boxR15LRRLLL = true := by decide +kernel

theorem areaR15LRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRRLLL boxR15LRRLLL).symm.trans geometryR15LRRLLL) hit

def boxR15LRRLLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(12378143575827807,12916323731298582),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15LRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15LRRLLR : EfficientHigh.check ruleR15LRRLLR boxR15LRRLLR = true := by decide +kernel

theorem areaR15LRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRRLLR boxR15LRRLLR).symm.trans geometryR15LRRLLR) hit

theorem areaR15LRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRRLL 6 hit with left | right
  · exact areaR15LRRLLL p w left
  · exact areaR15LRRLLR p w right

def boxR15LRRLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(12378143575827807,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15LRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LRRLR : EfficientHigh.check ruleR15LRRLR boxR15LRRLR = true := by decide +kernel

theorem areaR15LRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRRLR boxR15LRRLR).symm.trans geometryR15LRRLR) hit

theorem areaR15LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRRL 3 hit with left | right
  · exact areaR15LRRLL p w left
  · exact areaR15LRRLR p w right

def boxR15LRRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12378143575827807,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR15LRRR : EfficientHigh.check ruleR15LRRR boxR15LRRR = true := by decide +kernel

theorem areaR15LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRRR boxR15LRRR).symm.trans geometryR15LRRR) hit

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRR 5 hit with left | right
  · exact areaR15LRRL p w left
  · exact areaR15LRRR p w right

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 4 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(17685594380071100,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (366,9440,8,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0366B002
