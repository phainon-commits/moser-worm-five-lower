import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0270B024
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-10878787173485114,-5439393586742557),(1788331854016758,8610882487532388),(-5439393586742557,0),(8610882487532388,16995210134802009),(-2719696793371279,0),(0,4305441243766194)]

def boxR00L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,-5439393586742557),(1788331854016758,8610882487532388),(-5439393586742557,0),(8610882487532388,16995210134802009),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(1788331854016758,8610882487532388),(-5439393586742557,0),(8610882487532388,16995210134802009),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(1788331854016758,8610882487532388),(-5439393586742557,0),(8610882487532388,16995210134802009),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(1788331854016758,8610882487532388),(-5439393586742557,0),(8610882487532388,16995210134802009),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit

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

theorem source_R00 : stationaryView.lookup (270,27131,24,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-5439393586742557,0),(132375564855196,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR01L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-5439393586742557,0),(132375564855196,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(132375564855196,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,0),(132375564855196,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(132375564855196,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(132375564855196,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(132375564855196,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RRLL : EfficientHigh.check ruleR01RRLL boxR01RRLL = true := by decide +kernel

theorem areaR01RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLL boxR01RRLL).symm.trans geometryR01RRLL) hit

def boxR01RRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(132375564855196,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RRLR : EfficientHigh.check ruleR01RRLR boxR01RRLR = true := by decide +kernel

theorem areaR01RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLR boxR01RRLR).symm.trans geometryR01RRLR) hit

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRL 6 hit with left | right
  · exact areaR01RRLL p w left
  · exact areaR01RRLR p w right

def boxR01RRR : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(132375564855196,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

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

theorem source_R01 : stationaryView.lookup (270,27131,25,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-5439393586742557,0),(142297895554219,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR02L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-5439393586742557,0),(142297895554219,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(142297895554219,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,0),(142297895554219,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(142297895554219,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(142297895554219,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(142297895554219,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) .done .done))

theorem geometryR02RRLL : EfficientHigh.check ruleR02RRLL boxR02RRLL = true := by decide +kernel

theorem areaR02RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLL boxR02RRLL).symm.trans geometryR02RRLL) hit

def boxR02RRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(142297895554219,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RRLR : EfficientHigh.check ruleR02RRLR boxR02RRLR = true := by decide +kernel

theorem areaR02RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLR boxR02RRLR).symm.trans geometryR02RRLR) hit

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRL 6 hit with left | right
  · exact areaR02RRLL p w left
  · exact areaR02RRLR p w right

def boxR02RRR : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(142297895554219,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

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

theorem source_R02 : stationaryView.lookup (270,27131,26,0) = some boxR02 := by native_decide

def boxR03 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-10878787173485114,-5439393586742557),(1956951668097092,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16397168853660166),(-2719696793371279,0),(0,4305441243766194)]

def boxR03L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-10878787173485114,-5439393586742557),(1956951668097092,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16397168853660166),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(1956951668097092,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16397168853660166),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(1956951668097092,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16397168853660166),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(1956951668097092,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16397168853660166),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit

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

theorem source_R03 : stationaryView.lookup (270,27131,27,0) = some boxR03 := by native_decide

def boxR04 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-5439393586742557,0),(448228499105407,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16397167412508285),(-2719696793371279,0),(0,4305441243766194)]

def boxR04L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-5439393586742557,0),(448228499105407,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16397167412508285),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(448228499105407,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16397167412508285),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) (.branch (2,1) .done .done) .done)) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (270,27131,28,0) = some boxR04 := by native_decide

def boxR05 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR05L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RRLLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,12379916066049770),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05RRLLL : EfficientHigh.check ruleR05RRLLL boxR05RRLLL = true := by decide +kernel

theorem areaR05RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLLL boxR05RRLLL).symm.trans geometryR05RRLLL) hit

def boxR05RRLLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done (.branch (2,0) (.branch (2,3) (.branch (0,0) .done .done) .done) .done)) .done))

theorem geometryR05RRLLR : EfficientHigh.check ruleR05RRLLR boxR05RRLLR = true := by decide +kernel

theorem areaR05RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLLR boxR05RRLLR).symm.trans geometryR05RRLLR) hit

theorem areaR05RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRLL 2 hit with left | right
  · exact areaR05RRLLL p w left
  · exact areaR05RRLLR p w right

def boxR05RRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RRLR : EfficientHigh.check ruleR05RRLR boxR05RRLR = true := by decide +kernel

theorem areaR05RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLR boxR05RRLR).symm.trans geometryR05RRLR) hit

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRL 4 hit with left | right
  · exact areaR05RRLL p w left
  · exact areaR05RRLR p w right

def boxR05RRR : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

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

theorem source_R05 : stationaryView.lookup (270,27131,29,0) = some boxR05 := by native_decide

def boxR06 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR06L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RRLLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,12379916066049770),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLLL : EfficientHigh.check ruleR06RRLLL boxR06RRLLL = true := by decide +kernel

theorem areaR06RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLL boxR06RRLLL).symm.trans geometryR06RRLLL) hit

def boxR06RRLLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done .done) .done))

theorem geometryR06RRLLR : EfficientHigh.check ruleR06RRLLR boxR06RRLLR = true := by decide +kernel

theorem areaR06RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLR boxR06RRLLR).symm.trans geometryR06RRLLR) hit

theorem areaR06RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLL 2 hit with left | right
  · exact areaR06RRLLL p w left
  · exact areaR06RRLLR p w right

def boxR06RRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLR : EfficientHigh.check ruleR06RRLR boxR06RRLR = true := by decide +kernel

theorem areaR06RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLR boxR06RRLR).symm.trans geometryR06RRLR) hit

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRL 4 hit with left | right
  · exact areaR06RRLL p w left
  · exact areaR06RRLR p w right

def boxR06RRR : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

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

theorem source_R06 : stationaryView.lookup (270,27131,30,0) = some boxR06 := by native_decide

def boxR07 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR07L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RRLLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,12379916066049770),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07RRLLL : EfficientHigh.check ruleR07RRLLL boxR07RRLLL = true := by decide +kernel

theorem areaR07RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLLL boxR07RRLLL).symm.trans geometryR07RRLLL) hit

def boxR07RRLLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RRLLRL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RRLLRLL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR07RRLLRLLL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(1055700678154934,4833291582843661),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07RRLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RRLLRLLL : EfficientHigh.check ruleR07RRLLRLLL boxR07RRLLRLLL = true := by decide +kernel

theorem areaR07RRLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLLRLLL boxR07RRLLRLLL).symm.trans geometryR07RRLLRLLL) hit

def boxR07RRLLRLLR : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(4833291582843661,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07RRLLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RRLLRLLR : EfficientHigh.check ruleR07RRLLRLLR boxR07RRLLRLLR = true := by decide +kernel

theorem areaR07RRLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLLRLLR boxR07RRLLRLLR).symm.trans geometryR07RRLLRLLR) hit

theorem areaR07RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLLRLL 6 hit with left | right
  · exact areaR07RRLLRLLL p w left
  · exact areaR07RRLLRLLR p w right

def boxR07RRLLRLR : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR07RRLLRLR : EfficientHigh.check ruleR07RRLLRLR boxR07RRLLRLR = true := by decide +kernel

theorem areaR07RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLLRLR boxR07RRLLRLR).symm.trans geometryR07RRLLRLR) hit

theorem areaR07RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLLRL 8 hit with left | right
  · exact areaR07RRLLRLL p w left
  · exact areaR07RRLLRLR p w right

def boxR07RRLLRR : Box := [(15327515129394953,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07RRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07RRLLRR : EfficientHigh.check ruleR07RRLLRR boxR07RRLLRR = true := by decide +kernel

theorem areaR07RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLLRR boxR07RRLLRR).symm.trans geometryR07RRLLRR) hit

theorem areaR07RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLLR 0 hit with left | right
  · exact areaR07RRLLRL p w left
  · exact areaR07RRLLRR p w right

theorem areaR07RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLL 2 hit with left | right
  · exact areaR07RRLLL p w left
  · exact areaR07RRLLR p w right

def boxR07RRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RRLR : EfficientHigh.check ruleR07RRLR boxR07RRLR = true := by decide +kernel

theorem areaR07RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLR boxR07RRLR).symm.trans geometryR07RRLR) hit

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRL 4 hit with left | right
  · exact areaR07RRLL p w left
  · exact areaR07RRLR p w right

def boxR07RRR : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(1055700678154934,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 0 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (270,27131,31,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR08L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RRLLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,12379916066049770),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLLL : EfficientHigh.check ruleR08RRLLL boxR08RRLLL = true := by decide +kernel

theorem areaR08RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLL boxR08RRLLL).symm.trans geometryR08RRLLL) hit

def boxR08RRLLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RRLLRL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RRLLRLL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR08RRLLRLLL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(124808076329333,4367845281930860),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08RRLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLLRLLL : EfficientHigh.check ruleR08RRLLRLLL boxR08RRLLRLLL = true := by decide +kernel

theorem areaR08RRLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLRLLL boxR08RRLLRLLL).symm.trans geometryR08RRLLRLLL) hit

def boxR08RRLLRLLR : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(4367845281930860,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR08RRLLRLLRL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,13264195785053325),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(4367845281930860,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08RRLLRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLLRLLRL : EfficientHigh.check ruleR08RRLLRLLRL boxR08RRLLRLLRL = true := by decide +kernel

theorem areaR08RRLLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLRLLRL boxR08RRLLRLLRL).symm.trans geometryR08RRLLRLLRL) hit

def boxR08RRLLRLLRR : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(13264195785053325,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(4367845281930860,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08RRLLRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08RRLLRLLRR : EfficientHigh.check ruleR08RRLLRLLRR boxR08RRLLRLLRR = true := by decide +kernel

theorem areaR08RRLLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLRLLRR boxR08RRLLRLLRR).symm.trans geometryR08RRLLRLLRR) hit

theorem areaR08RRLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLLRLLR 2 hit with left | right
  · exact areaR08RRLLRLLRL p w left
  · exact areaR08RRLLRLLRR p w right

theorem areaR08RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLLRLL 6 hit with left | right
  · exact areaR08RRLLRLLL p w left
  · exact areaR08RRLLRLLR p w right

def boxR08RRLLRLR : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08RRLLRLR : EfficientHigh.check ruleR08RRLLRLR boxR08RRLLRLR = true := by decide +kernel

theorem areaR08RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLRLR boxR08RRLLRLR).symm.trans geometryR08RRLLRLR) hit

theorem areaR08RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLLRL 8 hit with left | right
  · exact areaR08RRLLRLL p w left
  · exact areaR08RRLLRLR p w right

def boxR08RRLLRR : Box := [(15327515129394953,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08RRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLLRR : EfficientHigh.check ruleR08RRLLRR boxR08RRLLRR = true := by decide +kernel

theorem areaR08RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLRR boxR08RRLLRR).symm.trans geometryR08RRLLRR) hit

theorem areaR08RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLLR 0 hit with left | right
  · exact areaR08RRLLRL p w left
  · exact areaR08RRLLRR p w right

theorem areaR08RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLL 2 hit with left | right
  · exact areaR08RRLLL p w left
  · exact areaR08RRLLR p w right

def boxR08RRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(12916323731298582,17221764975064777),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLR : EfficientHigh.check ruleR08RRLR boxR08RRLR = true := by decide +kernel

theorem areaR08RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLR boxR08RRLR).symm.trans geometryR08RRLR) hit

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRL 4 hit with left | right
  · exact areaR08RRLL p w left
  · exact areaR08RRLR p w right

def boxR08RRR : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(124808076329333,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 0 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (270,27131,32,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,15313864352381183),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR09L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,15313864352381183),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,15313864352381183),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(8610882487532388,15313864352381183),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit

def boxR09RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,15313864352381183),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,15313864352381183),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,11962373419956785),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RRLLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,12379916066049770),(-10878787173485114,-5439393586742557),(8610882487532388,11962373419956785),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLLL : EfficientHigh.check ruleR09RRLLL boxR09RRLLL = true := by decide +kernel

theorem areaR09RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLL boxR09RRLLL).symm.trans geometryR09RRLLL) hit

def boxR09RRLLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,11962373419956785),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RRLLRL : Box := [(14148475504056880,15327515129394953),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,11962373419956785),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RRLLRLL : Box := [(14148475504056880,15327515129394953),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,11962373419956785),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR09RRLLRLLL : Box := [(14148475504056880,15327515129394953),(127336279536511924,134410517288540364),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,11962373419956785),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR09RRLLRLLLL : Box := [(14148475504056880,15327515129394953),(127336279536511924,134410517288540364),(12379916066049770,13264195785053325),(-10878787173485114,-5439393586742557),(8610882487532388,11962373419956785),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09RRLLRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLLRLLLL : EfficientHigh.check ruleR09RRLLRLLLL boxR09RRLLRLLLL = true := by decide +kernel

theorem areaR09RRLLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLRLLLL boxR09RRLLRLLLL).symm.trans geometryR09RRLLRLLLL) hit

def boxR09RRLLRLLLR : Box := [(14148475504056880,15327515129394953),(127336279536511924,134410517288540364),(13264195785053325,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,11962373419956785),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09RRLLRLLLR : FullHigh.Rule := .corner [⟨⟨34804427739371520,[0, 9, 5, 1, 11, 4]⟩,.terminal⟩,⟨⟨37253166298556416,[4, 0, 9, 8, 1, 11]⟩,.terminal⟩] .done

theorem geometryR09RRLLRLLLR : EfficientHigh.check ruleR09RRLLRLLLR boxR09RRLLRLLLR = true := by decide +kernel

theorem areaR09RRLLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLRLLLR boxR09RRLLRLLLR).symm.trans geometryR09RRLLRLLLR) hit

theorem areaR09RRLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLLRLLL 2 hit with left | right
  · exact areaR09RRLLRLLLL p w left
  · exact areaR09RRLLRLLLR p w right

def boxR09RRLLRLLR : Box := [(14148475504056880,15327515129394953),(134410517288540364,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,11962373419956785),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09RRLLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLLRLLR : EfficientHigh.check ruleR09RRLLRLLR boxR09RRLLRLLR = true := by decide +kernel

theorem areaR09RRLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLRLLR boxR09RRLLRLLR).symm.trans geometryR09RRLLRLLR) hit

theorem areaR09RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLLRLL 1 hit with left | right
  · exact areaR09RRLLRLLL p w left
  · exact areaR09RRLLRLLR p w right

def boxR09RRLLRLR : Box := [(14148475504056880,15327515129394953),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,11962373419956785),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09RRLLRLR : EfficientHigh.check ruleR09RRLLRLR boxR09RRLLRLR = true := by decide +kernel

theorem areaR09RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLRLR boxR09RRLLRLR).symm.trans geometryR09RRLLRLR) hit

theorem areaR09RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLLRL 8 hit with left | right
  · exact areaR09RRLLRLL p w left
  · exact areaR09RRLLRLR p w right

def boxR09RRLLRR : Box := [(15327515129394953,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,11962373419956785),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09RRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLLRR : EfficientHigh.check ruleR09RRLLRR boxR09RRLLRR = true := by decide +kernel

theorem areaR09RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLRR boxR09RRLLRR).symm.trans geometryR09RRLLRR) hit

theorem areaR09RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLLR 0 hit with left | right
  · exact areaR09RRLLRL p w left
  · exact areaR09RRLLRR p w right

theorem areaR09RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLL 2 hit with left | right
  · exact areaR09RRLLL p w left
  · exact areaR09RRLLR p w right

def boxR09RRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(11962373419956785,15313864352381183),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLR : EfficientHigh.check ruleR09RRLR boxR09RRLR = true := by decide +kernel

theorem areaR09RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLR boxR09RRLR).symm.trans geometryR09RRLR) hit

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRL 4 hit with left | right
  · exact areaR09RRLL p w left
  · exact areaR09RRLR p w right

def boxR09RRR : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,15313864352381183),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 0 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 2 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (270,27131,33,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,15313865793533063),(-5439393586742557,0),(2215757325723416,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR10L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,15313865793533063),(-5439393586742557,0),(2215757325723416,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,15313865793533063),(-5439393586742557,0),(2215757325723416,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(8610882487532388,15313865793533063),(-5439393586742557,0),(2215757325723416,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit

def boxR10RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,15313865793533063),(-5439393586742557,0),(2215757325723416,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,15313865793533063),(-5439393586742557,0),(2215757325723416,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,11962374140532725),(-5439393586742557,0),(2215757325723416,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RRLLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,12379916066049770),(-10878787173485114,-5439393586742557),(8610882487532388,11962374140532725),(-5439393586742557,0),(2215757325723416,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10RRLLL : EfficientHigh.check ruleR10RRLLL boxR10RRLLL = true := by decide +kernel

theorem areaR10RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLLL boxR10RRLLL).symm.trans geometryR10RRLLL) hit

def boxR10RRLLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,11962374140532725),(-5439393586742557,0),(2215757325723416,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) (.branch (2,1) .done .done) .done) .done))

theorem geometryR10RRLLR : EfficientHigh.check ruleR10RRLLR boxR10RRLLR = true := by decide +kernel

theorem areaR10RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLLR boxR10RRLLR).symm.trans geometryR10RRLLR) hit

theorem areaR10RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLL 2 hit with left | right
  · exact areaR10RRLLL p w left
  · exact areaR10RRLLR p w right

def boxR10RRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(11962374140532725,15313865793533063),(-5439393586742557,0),(2215757325723416,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10RRLR : EfficientHigh.check ruleR10RRLR boxR10RRLR = true := by decide +kernel

theorem areaR10RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLR boxR10RRLR).symm.trans geometryR10RRLR) hit

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRL 4 hit with left | right
  · exact areaR10RRLL p w left
  · exact areaR10RRLR p w right

def boxR10RRR : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,15313865793533063),(-5439393586742557,0),(2215757325723416,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 0 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (270,27131,34,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-5439393586742557,0),(8610882487532388,15525441301147227),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR11L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-5439393586742557,0),(8610882487532388,15525441301147227),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(8610882487532388,15525441301147227),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(8610882487532388,15525441301147227),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit

def boxR11RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,0),(8610882487532388,15525441301147227),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,0),(8610882487532388,15525441301147227),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,0),(8610882487532388,12068161894339807),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RRLLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,12379916066049770),(-5439393586742557,0),(8610882487532388,12068161894339807),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLLL : EfficientHigh.check ruleR11RRLLL boxR11RRLLL = true := by decide +kernel

theorem areaR11RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLL boxR11RRLLL).symm.trans geometryR11RRLLL) hit

def boxR11RRLLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-5439393586742557,0),(8610882487532388,12068161894339807),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) (.branch (2,1) .done .done) .done) .done))

theorem geometryR11RRLLR : EfficientHigh.check ruleR11RRLLR boxR11RRLLR = true := by decide +kernel

theorem areaR11RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLR boxR11RRLLR).symm.trans geometryR11RRLLR) hit

theorem areaR11RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLL 2 hit with left | right
  · exact areaR11RRLLL p w left
  · exact areaR11RRLLR p w right

def boxR11RRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,0),(12068161894339807,15525441301147227),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLR : EfficientHigh.check ruleR11RRLR boxR11RRLR = true := by decide +kernel

theorem areaR11RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLR boxR11RRLR).symm.trans geometryR11RRLR) hit

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRL 4 hit with left | right
  · exact areaR11RRLL p w left
  · exact areaR11RRLR p w right

def boxR11RRR : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,0),(8610882487532388,15525441301147227),(-10878787173485114,-5439393586742557),(2782433377332430,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 0 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (270,27131,35,0) = some boxR11 := by native_decide

def boxR12 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR12L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RRLLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,12379916066049770),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12RRLLL : EfficientHigh.check ruleR12RRLLL boxR12RRLLL = true := by decide +kernel

theorem areaR12RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLL boxR12RRLLL).symm.trans geometryR12RRLLL) hit

def boxR12RRLLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RRLLR : EfficientHigh.check ruleR12RRLLR boxR12RRLLR = true := by decide +kernel

theorem areaR12RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLR boxR12RRLLR).symm.trans geometryR12RRLLR) hit

theorem areaR12RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLL 2 hit with left | right
  · exact areaR12RRLLL p w left
  · exact areaR12RRLLR p w right

def boxR12RRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12RRLR : EfficientHigh.check ruleR12RRLR boxR12RRLR = true := by decide +kernel

theorem areaR12RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLR boxR12RRLR).symm.trans geometryR12RRLR) hit

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRL 4 hit with left | right
  · exact areaR12RRLL p w left
  · exact areaR12RRLR p w right

def boxR12RRR : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 0 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (270,27131,38,0) = some boxR12 := by native_decide

def boxR13 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RRLLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,12379916066049770),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13RRLLL : EfficientHigh.check ruleR13RRLLL boxR13RRLLL = true := by decide +kernel

theorem areaR13RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLL boxR13RRLLL).symm.trans geometryR13RRLLL) hit

def boxR13RRLLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RRLLRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-5439393586742557,0),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR13RRLLRL : EfficientHigh.check ruleR13RRLLRL boxR13RRLLRL = true := by decide +kernel

theorem areaR13RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRL boxR13RRLLRL).symm.trans geometryR13RRLLRL) hit

def boxR13RRLLRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-5439393586742557,0),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RRLLRRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-5439393586742557,0),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13RRLLRRL : EfficientHigh.check ruleR13RRLLRRL boxR13RRLLRRL = true := by decide +kernel

theorem areaR13RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRRL boxR13RRLLRRL).symm.trans geometryR13RRLLRRL) hit

def boxR13RRLLRRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-5439393586742557,0),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13RRLLRRR : EfficientHigh.check ruleR13RRLLRRR boxR13RRLLRRR = true := by decide +kernel

theorem areaR13RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRRR boxR13RRLLRRR).symm.trans geometryR13RRLLRRR) hit

theorem areaR13RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLRR 8 hit with left | right
  · exact areaR13RRLLRRL p w left
  · exact areaR13RRLLRRR p w right

theorem areaR13RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLR 4 hit with left | right
  · exact areaR13RRLLRL p w left
  · exact areaR13RRLLRR p w right

theorem areaR13RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLL 2 hit with left | right
  · exact areaR13RRLLL p w left
  · exact areaR13RRLLR p w right

def boxR13RRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13RRLR : EfficientHigh.check ruleR13RRLR boxR13RRLR = true := by decide +kernel

theorem areaR13RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLR boxR13RRLR).symm.trans geometryR13RRLR) hit

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRL 4 hit with left | right
  · exact areaR13RRLL p w left
  · exact areaR13RRLR p w right

def boxR13RRR : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 0 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (270,27131,39,0) = some boxR13 := by native_decide

def boxR14 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR14L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit

def boxR14RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RRLLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,12379916066049770),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14RRLLL : EfficientHigh.check ruleR14RRLLL boxR14RRLLL = true := by decide +kernel

theorem areaR14RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLL boxR14RRLLL).symm.trans geometryR14RRLLL) hit

def boxR14RRLLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RRLLRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done .done) .done)

theorem geometryR14RRLLRL : EfficientHigh.check ruleR14RRLLRL boxR14RRLLRL = true := by decide +kernel

theorem areaR14RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLRL boxR14RRLLRL).symm.trans geometryR14RRLLRL) hit

def boxR14RRLLRR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14RRLLRR : EfficientHigh.check ruleR14RRLLRR boxR14RRLLRR = true := by decide +kernel

theorem areaR14RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLRR boxR14RRLLRR).symm.trans geometryR14RRLLRR) hit

theorem areaR14RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLLR 4 hit with left | right
  · exact areaR14RRLLRL p w left
  · exact areaR14RRLLRR p w right

theorem areaR14RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLL 2 hit with left | right
  · exact areaR14RRLLL p w left
  · exact areaR14RRLLR p w right

def boxR14RRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14RRLR : EfficientHigh.check ruleR14RRLR boxR14RRLR = true := by decide +kernel

theorem areaR14RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLR boxR14RRLR).symm.trans geometryR14RRLR) hit

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRL 4 hit with left | right
  · exact areaR14RRLL p w left
  · exact areaR14RRLR p w right

def boxR14RRR : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 0 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (270,27131,41,0) = some boxR14 := by native_decide

def boxR15 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR15L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit

def boxR15RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15RRLL : FullHigh.Rule := .corner [⟨⟨43194859428636160,[0, 2, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨28862734609291776,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (1,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)

theorem geometryR15RRLL : EfficientHigh.check ruleR15RRLL boxR15RRLL = true := by decide +kernel

theorem areaR15RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLL boxR15RRLL).symm.trans geometryR15RRLL) hit

def boxR15RRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15RRLR : EfficientHigh.check ruleR15RRLR boxR15RRLR = true := by decide +kernel

theorem areaR15RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLR boxR15RRLR).symm.trans geometryR15RRLR) hit

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRL 4 hit with left | right
  · exact areaR15RRLL p w left
  · exact areaR15RRLR p w right

def boxR15RRR : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 0 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (270,27131,42,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0270B024
