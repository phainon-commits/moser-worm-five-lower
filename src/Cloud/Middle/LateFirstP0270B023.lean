import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0270B023
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(2036110538027458,4305441243766194),(-1359848396685640,-679924198342820),(0,2152720621883097)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (270,26949,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,3761533230145346),(-2719696793371279,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨15211701242432000,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10320462833883392,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨46525429961612544,[0, 9, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (270,26949,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR02L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) (.branch (1,3) .done .done) .done) .done))

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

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

theorem source_R02 : stationaryView.lookup (270,27131,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR03L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RRLL : FullHigh.Rule := .corner [⟨⟨50824653166385920,[11, 4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨16810884916632832,[2, 1, 11, 4, 7, 0]⟩,.terminal⟩,⟨⟨4422055954909184,[8, 1, 11, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR03RRLL : EfficientHigh.check ruleR03RRLL boxR03RRLL = true := by decide +kernel

theorem areaR03RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLL boxR03RRLL).symm.trans geometryR03RRLL) hit

def boxR03RRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RRLRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,12379916066049770),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03RRLRL : EfficientHigh.check ruleR03RRLRL boxR03RRLRL = true := by decide +kernel

theorem areaR03RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLRL boxR03RRLRL).symm.trans geometryR03RRLRL) hit

def boxR03RRLRR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RRLRRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RRLRRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR03RRLRRLLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RRLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03RRLRRLLL : EfficientHigh.check ruleR03RRLRRLLL boxR03RRLRRLLL = true := by decide +kernel

theorem areaR03RRLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLRRLLL boxR03RRLRRLLL).symm.trans geometryR03RRLRRLLL) hit

def boxR03RRLRRLLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RRLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RRLRRLLR : EfficientHigh.check ruleR03RRLRRLLR boxR03RRLRRLLR = true := by decide +kernel

theorem areaR03RRLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLRRLLR boxR03RRLRRLLR).symm.trans geometryR03RRLRRLLR) hit

theorem areaR03RRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLRRLL 6 hit with left | right
  · exact areaR03RRLRRLLL p w left
  · exact areaR03RRLRRLLR p w right

def boxR03RRLRRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03RRLRRLRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03RRLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03RRLRRLRL : EfficientHigh.check ruleR03RRLRRLRL boxR03RRLRRLRL = true := by decide +kernel

theorem areaR03RRLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLRRLRL boxR03RRLRRLRL).symm.trans geometryR03RRLRRLRL) hit

def boxR03RRLRRLRR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03RRLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03RRLRRLRR : EfficientHigh.check ruleR03RRLRRLRR boxR03RRLRRLRR = true := by decide +kernel

theorem areaR03RRLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLRRLRR boxR03RRLRRLRR).symm.trans geometryR03RRLRRLRR) hit

theorem areaR03RRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLRRLR 6 hit with left | right
  · exact areaR03RRLRRLRL p w left
  · exact areaR03RRLRRLRR p w right

theorem areaR03RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLRRL 8 hit with left | right
  · exact areaR03RRLRRLL p w left
  · exact areaR03RRLRRLR p w right

def boxR03RRLRRR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RRLRRRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR03RRLRRRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RRLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03RRLRRRLL : EfficientHigh.check ruleR03RRLRRRLL boxR03RRLRRRLL = true := by decide +kernel

theorem areaR03RRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLRRRLL boxR03RRLRRRLL).symm.trans geometryR03RRLRRRLL) hit

def boxR03RRLRRRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR03RRLRRRLRL : Box := [(14148475504056880,15327515129394953),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR03RRLRRRLRLL : Box := [(14148475504056880,15327515129394953),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,1076360310941548)]

def boxR03RRLRRRLRLLL : Box := [(14148475504056880,15327515129394953),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,538180155470774)]

def ruleR03RRLRRRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,3) (.branch (1,0) .done (.branch (0,1) (.branch (0,0) (.branch (2,0) (.branch (2,1) .done .done) .done) .done) .done)) .done))

theorem geometryR03RRLRRRLRLLL : EfficientHigh.check ruleR03RRLRRRLRLLL boxR03RRLRRRLRLLL = true := by decide +kernel

theorem areaR03RRLRRRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRRRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLRRRLRLLL boxR03RRLRRRLRLLL).symm.trans geometryR03RRLRRRLRLLL) hit

def boxR03RRLRRRLRLLR : Box := [(14148475504056880,15327515129394953),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(538180155470774,1076360310941548)]

def ruleR03RRLRRRLRLLR : FullHigh.Rule := .corner [⟨⟨59029004323929088,[11, 4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨4275184537534464,[8, 1, 11, 4, 7, 0]⟩,.terminal⟩,⟨⟨8753405176464384,[9, 1, 11, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR03RRLRRRLRLLR : EfficientHigh.check ruleR03RRLRRRLRLLR boxR03RRLRRRLRLLR = true := by decide +kernel

theorem areaR03RRLRRRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRRRLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLRRRLRLLR boxR03RRLRRRLRLLR).symm.trans geometryR03RRLRRRLRLLR) hit

theorem areaR03RRLRRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRRRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLRRRLRLL 8 hit with left | right
  · exact areaR03RRLRRRLRLLL p w left
  · exact areaR03RRLRRRLRLLR p w right

def boxR03RRLRRRLRLR : Box := [(14148475504056880,15327515129394953),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR03RRLRRRLRLR : FullHigh.Rule := .corner [⟨⟨59029004323929088,[11, 4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨4275184537534464,[8, 1, 11, 4, 7, 0]⟩,.terminal⟩,⟨⟨8753405176464384,[1, 11, 4, 7, 0, 9]⟩,.terminal⟩] .done

theorem geometryR03RRLRRRLRLR : EfficientHigh.check ruleR03RRLRRRLRLR boxR03RRLRRRLRLR = true := by decide +kernel

theorem areaR03RRLRRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRRRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLRRRLRLR boxR03RRLRRRLRLR).symm.trans geometryR03RRLRRRLRLR) hit

theorem areaR03RRLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLRRRLRL 8 hit with left | right
  · exact areaR03RRLRRRLRLL p w left
  · exact areaR03RRLRRRLRLR p w right

def boxR03RRLRRRLRR : Box := [(15327515129394953,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RRLRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03RRLRRRLRR : EfficientHigh.check ruleR03RRLRRRLRR boxR03RRLRRRLRR = true := by decide +kernel

theorem areaR03RRLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLRRRLRR boxR03RRLRRRLRR).symm.trans geometryR03RRLRRRLRR) hit

theorem areaR03RRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLRRRLR 0 hit with left | right
  · exact areaR03RRLRRRLRL p w left
  · exact areaR03RRLRRRLRR p w right

theorem areaR03RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLRRRL 6 hit with left | right
  · exact areaR03RRLRRRLL p w left
  · exact areaR03RRLRRRLR p w right

def boxR03RRLRRRR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03RRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done (.branch (1,3) (.branch (1,0) .done (.branch (0,1) .done .done)) .done))

theorem geometryR03RRLRRRR : EfficientHigh.check ruleR03RRLRRRR boxR03RRLRRRR = true := by decide +kernel

theorem areaR03RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLRRRR boxR03RRLRRRR).symm.trans geometryR03RRLRRRR) hit

theorem areaR03RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLRRR 8 hit with left | right
  · exact areaR03RRLRRRL p w left
  · exact areaR03RRLRRRR p w right

theorem areaR03RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLRR 4 hit with left | right
  · exact areaR03RRLRRL p w left
  · exact areaR03RRLRRR p w right

theorem areaR03RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLR 2 hit with left | right
  · exact areaR03RRLRL p w left
  · exact areaR03RRLRR p w right

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRL 4 hit with left | right
  · exact areaR03RRLL p w left
  · exact areaR03RRLR p w right

def boxR03RRR : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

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

theorem source_R03 : stationaryView.lookup (270,27131,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-10878787173485114,-5439393586742557),(954461920259466,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16646518393220893),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (270,27131,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-10878787173485114,-5439393586742557),(1979371667906053,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15298311441284036),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 7 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 6 true) .terminal .terminal)) .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (270,27131,7,0) = some boxR05 := by native_decide

def boxR06 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-5439393586742557,0),(556762367821275,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15298310720708096),(-2719696793371279,0),(0,4305441243766194)]

def boxR06L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-5439393586742557,0),(556762367821275,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15298310720708096),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(556762367821275,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15298310720708096),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(556762367821275,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15298310720708096),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,0),(556762367821275,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15298310720708096),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,0),(556762367821275,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15298310720708096),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,0),(556762367821275,4583822427676831),(-16318180760227671,-10878787173485114),(8610882487532388,15298310720708096),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06RRLL : EfficientHigh.check ruleR06RRLL boxR06RRLL = true := by decide +kernel

theorem areaR06RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLL boxR06RRLL).symm.trans geometryR06RRLL) hit

def boxR06RRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,0),(4583822427676831,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15298310720708096),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLR : EfficientHigh.check ruleR06RRLR boxR06RRLR = true := by decide +kernel

theorem areaR06RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLR boxR06RRLR).symm.trans geometryR06RRLR) hit

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRL 4 hit with left | right
  · exact areaR06RRLL p w left
  · exact areaR06RRLR p w right

def boxR06RRR : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,0),(556762367821275,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15298310720708096),(-2719696793371279,0),(0,4305441243766194)]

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

theorem source_R06 : stationaryView.lookup (270,27131,9,0) = some boxR06 := by native_decide

def boxR07 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(1820805329345891,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR07L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(1820805329345891,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(1820805329345891,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(1820805329345891,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(1820805329345891,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(1820805329345891,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) (.branch (1,0) .done .done) .done) .done))

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit

def boxR07RRR : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(1820805329345891,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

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

theorem source_R07 : stationaryView.lookup (270,27131,10,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,16530747780335796),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR08L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16530747780335796),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,16530747780335796),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(8610882487532388,16530747780335796),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,16530747780335796),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,16530747780335796),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,16530747780335796),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RRLLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,12379916066049770),(-10878787173485114,-5439393586742557),(8610882487532388,16530747780335796),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLLL : EfficientHigh.check ruleR08RRLLL boxR08RRLLL = true := by decide +kernel

theorem areaR08RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLL boxR08RRLLL).symm.trans geometryR08RRLLL) hit

def boxR08RRLLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,16530747780335796),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RRLLRL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,16530747780335796),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RRLLRLL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,16530747780335796),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08RRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR08RRLLRLL : EfficientHigh.check ruleR08RRLLRLL boxR08RRLLRLL = true := by decide +kernel

theorem areaR08RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLRLL boxR08RRLLRLL).symm.trans geometryR08RRLLRLL) hit

def boxR08RRLLRLR : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,16530747780335796),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RRLLRLR : FullHigh.Rule := .corner [⟨⟨23644885486867456,[11, 4, 7, 0, 5, 1]⟩,.terminal⟩,⟨⟨48412708551060480,[1, 11, 4, 7, 0, 9]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR08RRLLRLR : EfficientHigh.check ruleR08RRLLRLR boxR08RRLLRLR = true := by decide +kernel

theorem areaR08RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLRLR boxR08RRLLRLR).symm.trans geometryR08RRLLRLR) hit

theorem areaR08RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLLRL 8 hit with left | right
  · exact areaR08RRLLRLL p w left
  · exact areaR08RRLLRLR p w right

def boxR08RRLLRR : Box := [(15327515129394953,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,16530747780335796),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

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

def boxR08RRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,16530747780335796),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLR : EfficientHigh.check ruleR08RRLR boxR08RRLR = true := by decide +kernel

theorem areaR08RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLR boxR08RRLR).symm.trans geometryR08RRLR) hit

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRL 6 hit with left | right
  · exact areaR08RRLL p w left
  · exact areaR08RRLR p w right

def boxR08RRR : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,16530747780335796),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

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

theorem source_R08 : stationaryView.lookup (270,27131,11,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,15947876784466759),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done (.branch (2,1) .done (.branch (2,0) (.branch (0,0) .done .done) .done))) .done)

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (270,27131,13,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-5439393586742557,0),(8610882487532388,14397879746186089),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (270,27131,15,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR11L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit

def boxR11RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit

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

theorem source_R11 : stationaryView.lookup (270,27131,16,0) = some boxR11 := by native_decide

def boxR12 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR12L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit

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

theorem source_R12 : stationaryView.lookup (270,27131,17,0) = some boxR12 := by native_decide

def boxR13 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR13L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit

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

theorem source_R13 : stationaryView.lookup (270,27131,18,0) = some boxR13 := by native_decide

def boxR14 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR14L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit

def boxR14RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RRLL : FullHigh.Rule := .corner [⟨⟨46323081814304512,[11, 4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨15059612303515136,[0, 2, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨10674899920108288,[4, 0, 2, 5, 1, 11]⟩,.terminal⟩] .done

theorem geometryR14RRLL : EfficientHigh.check ruleR14RRLL boxR14RRLL = true := by decide +kernel

theorem areaR14RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLL boxR14RRLL).symm.trans geometryR14RRLL) hit

def boxR14RRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RRLRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,12379916066049770),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14RRLRL : EfficientHigh.check ruleR14RRLRL boxR14RRLRL = true := by decide +kernel

theorem areaR14RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLRL boxR14RRLRL).symm.trans geometryR14RRLRL) hit

def boxR14RRLRR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RRLRRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RRLRRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14RRLRRLL : EfficientHigh.check ruleR14RRLRRLL boxR14RRLRRLL = true := by decide +kernel

theorem areaR14RRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLRRLL boxR14RRLRRLL).symm.trans geometryR14RRLRRLL) hit

def boxR14RRLRRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14RRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14RRLRRLR : EfficientHigh.check ruleR14RRLRRLR boxR14RRLRRLR = true := by decide +kernel

theorem areaR14RRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLRRLR boxR14RRLRRLR).symm.trans geometryR14RRLRRLR) hit

theorem areaR14RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLRRL 8 hit with left | right
  · exact areaR14RRLRRLL p w left
  · exact areaR14RRLRRLR p w right

def boxR14RRLRRR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RRLRRRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RRLRRRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RRLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14RRLRRRLL : EfficientHigh.check ruleR14RRLRRRLL boxR14RRLRRRLL = true := by decide +kernel

theorem areaR14RRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLRRRLL boxR14RRLRRRLL).symm.trans geometryR14RRLRRRLL) hit

def boxR14RRLRRRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RRLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR14RRLRRRLR : EfficientHigh.check ruleR14RRLRRRLR boxR14RRLRRRLR = true := by decide +kernel

theorem areaR14RRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLRRRLR boxR14RRLRRRLR).symm.trans geometryR14RRLRRRLR) hit

theorem areaR14RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLRRRL 6 hit with left | right
  · exact areaR14RRLRRRLL p w left
  · exact areaR14RRLRRRLR p w right

def boxR14RRLRRRR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14RRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14RRLRRRR : EfficientHigh.check ruleR14RRLRRRR boxR14RRLRRRR = true := by decide +kernel

theorem areaR14RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLRRRR boxR14RRLRRRR).symm.trans geometryR14RRLRRRR) hit

theorem areaR14RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLRRR 8 hit with left | right
  · exact areaR14RRLRRRL p w left
  · exact areaR14RRLRRRR p w right

theorem areaR14RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLRR 4 hit with left | right
  · exact areaR14RRLRRL p w left
  · exact areaR14RRLRRR p w right

theorem areaR14RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLR 2 hit with left | right
  · exact areaR14RRLRL p w left
  · exact areaR14RRLRR p w right

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRL 4 hit with left | right
  · exact areaR14RRLL p w left
  · exact areaR14RRLR p w right

def boxR14RRR : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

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

theorem source_R14 : stationaryView.lookup (270,27131,20,0) = some boxR14 := by native_decide

def boxR15 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-10878787173485114,-5439393586742557),(963782570048272,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR15L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,-5439393586742557),(963782570048272,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(963782570048272,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(963782570048272,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit

def boxR15RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(963782570048272,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit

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

theorem source_R15 : stationaryView.lookup (270,27131,23,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0270B023
