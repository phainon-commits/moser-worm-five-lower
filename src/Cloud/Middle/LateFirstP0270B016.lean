import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0270B016
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(5896064353565447,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (270,17828,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01RRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01RRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01RRLLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,12379916066049770),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01RRLLL : EfficientHigh.check ruleR01RRLLL boxR01RRLLL = true := by decide +kernel

theorem areaR01RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLL boxR01RRLLL).symm.trans geometryR01RRLLL) hit

def boxR01RRLLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01RRLLRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01RRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 11, 4, 7]⟩,(.cut 3 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR01RRLLRL : EfficientHigh.check ruleR01RRLLRL boxR01RRLLRL = true := by decide +kernel

theorem areaR01RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLRL boxR01RRLLRL).symm.trans geometryR01RRLLRL) hit

def boxR01RRLLRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01RRLLRRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR01RRLLRRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR01RRLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 1 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR01RRLLRRLL : EfficientHigh.check ruleR01RRLLRRLL boxR01RRLLRRLL = true := by decide +kernel

theorem areaR01RRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLRRLL boxR01RRLLRRLL).symm.trans geometryR01RRLLRRLL) hit

def boxR01RRLLRRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR01RRLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RRLLRRLR : EfficientHigh.check ruleR01RRLLRRLR boxR01RRLLRRLR = true := by decide +kernel

theorem areaR01RRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLRRLR boxR01RRLLRRLR).symm.trans geometryR01RRLLRRLR) hit

theorem areaR01RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLLRRL 6 hit with left | right
  · exact areaR01RRLLRRLL p w left
  · exact areaR01RRLLRRLR p w right

def boxR01RRLLRRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01RRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01RRLLRRR : EfficientHigh.check ruleR01RRLLRRR boxR01RRLLRRR = true := by decide +kernel

theorem areaR01RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLRRR boxR01RRLLRRR).symm.trans geometryR01RRLLRRR) hit

theorem areaR01RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLLRR 8 hit with left | right
  · exact areaR01RRLLRRL p w left
  · exact areaR01RRLLRRR p w right

theorem areaR01RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLLR 4 hit with left | right
  · exact areaR01RRLLRL p w left
  · exact areaR01RRLLRR p w right

theorem areaR01RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLL 2 hit with left | right
  · exact areaR01RRLLL p w left
  · exact areaR01RRLLR p w right

def boxR01RRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01RRLRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,12379916066049770),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01RRLRL : EfficientHigh.check ruleR01RRLRL boxR01RRLRL = true := by decide +kernel

theorem areaR01RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRL boxR01RRLRL).symm.trans geometryR01RRLRL) hit

def boxR01RRLRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01RRLRRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01RRLRRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR01RRLRRLLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR01RRLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RRLRRLLL : EfficientHigh.check ruleR01RRLRRLLL boxR01RRLRRLLL = true := by decide +kernel

theorem areaR01RRLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRLLL boxR01RRLRRLLL).symm.trans geometryR01RRLRRLLL) hit

def boxR01RRLRRLLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR01RRLRRLLR : FullHigh.Rule := .corner [⟨⟨19328499381054720,[7, 2, 5, 1, 11, 4]⟩,.terminal⟩,⟨⟨52729094656873216,[2, 1, 11, 4, 7, 9]⟩,.terminal⟩] .done

theorem geometryR01RRLRRLLR : EfficientHigh.check ruleR01RRLRRLLR boxR01RRLRRLLR = true := by decide +kernel

theorem areaR01RRLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRLLR boxR01RRLRRLLR).symm.trans geometryR01RRLRRLLR) hit

theorem areaR01RRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRLL 6 hit with left | right
  · exact areaR01RRLRRLLL p w left
  · exact areaR01RRLRRLLR p w right

def boxR01RRLRRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01RRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 1 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR01RRLRRLR : EfficientHigh.check ruleR01RRLRRLR boxR01RRLRRLR = true := by decide +kernel

theorem areaR01RRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRLR boxR01RRLRRLR).symm.trans geometryR01RRLRRLR) hit

theorem areaR01RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRL 8 hit with left | right
  · exact areaR01RRLRRLL p w left
  · exact areaR01RRLRRLR p w right

def boxR01RRLRRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01RRLRRRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR01RRLRRRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR01RRLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RRLRRRLL : EfficientHigh.check ruleR01RRLRRRLL boxR01RRLRRRLL = true := by decide +kernel

theorem areaR01RRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRRLL boxR01RRLRRRLL).symm.trans geometryR01RRLRRRLL) hit

def boxR01RRLRRRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR01RRLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done (.branch (2,1) (.branch (0,0) (.branch (0,1) .done .done) .done) .done))))

theorem geometryR01RRLRRRLR : EfficientHigh.check ruleR01RRLRRRLR boxR01RRLRRRLR = true := by decide +kernel

theorem areaR01RRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRRLR boxR01RRLRRRLR).symm.trans geometryR01RRLRRRLR) hit

theorem areaR01RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRRL 6 hit with left | right
  · exact areaR01RRLRRRLL p w left
  · exact areaR01RRLRRRLR p w right

def boxR01RRLRRRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01RRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (1,0) .done (.branch (0,1) (.branch (0,0) (.branch (1,3) .done .done) .done) .done)) .done))

theorem geometryR01RRLRRRR : EfficientHigh.check ruleR01RRLRRRR boxR01RRLRRRR = true := by decide +kernel

theorem areaR01RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRRR boxR01RRLRRRR).symm.trans geometryR01RRLRRRR) hit

theorem areaR01RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRR 8 hit with left | right
  · exact areaR01RRLRRRL p w left
  · exact areaR01RRLRRRR p w right

theorem areaR01RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRR 4 hit with left | right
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

def boxR01RRR : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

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

theorem source_R01 : stationaryView.lookup (270,17846,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(1611540708772523,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,16023928530942209),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] (.branch (0,0) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (270,17846,11,0) = some boxR02 := by native_decide

def boxR03 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(1619921006959134,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16646581803903646),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-16318180760227671,-10878787173485114),(1619921006959134,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16646581803903646),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(1619921006959134,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16646581803903646),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(1619921006959134,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16646581803903646),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(1619921006959134,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16646581803903646),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03RRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(1619921006959134,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16646581803903646),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03RRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(1619921006959134,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12628732145718017),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03RRLLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,12379916066049770),(-16318180760227671,-10878787173485114),(1619921006959134,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12628732145718017),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03RRLLL : EfficientHigh.check ruleR03RRLLL boxR03RRLLL = true := by decide +kernel

theorem areaR03RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLLL boxR03RRLLL).symm.trans geometryR03RRLLL) hit

def boxR03RRLLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(1619921006959134,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12628732145718017),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03RRLLRL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(1619921006959134,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12628732145718017),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03RRLLRLL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(1619921006959134,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12628732145718017),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR03RRLLRLLL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(1619921006959134,5115401747245761),(-16318180760227671,-10878787173485114),(8610882487532388,12628732145718017),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR03RRLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RRLLRLLL : EfficientHigh.check ruleR03RRLLRLLL boxR03RRLLRLLL = true := by decide +kernel

theorem areaR03RRLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLLRLLL boxR03RRLLRLLL).symm.trans geometryR03RRLLRLLL) hit

def boxR03RRLLRLLR : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(5115401747245761,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12628732145718017),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR03RRLLRLLRL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,13264195785053325),(-16318180760227671,-10878787173485114),(5115401747245761,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12628732145718017),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR03RRLLRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03RRLLRLLRL : EfficientHigh.check ruleR03RRLLRLLRL boxR03RRLLRLLRL = true := by decide +kernel

theorem areaR03RRLLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLLRLLRL boxR03RRLLRLLRL).symm.trans geometryR03RRLLRLLRL) hit

def boxR03RRLLRLLRR : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(13264195785053325,14148475504056880),(-16318180760227671,-10878787173485114),(5115401747245761,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12628732145718017),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR03RRLLRLLRRL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(13264195785053325,14148475504056880),(-16318180760227671,-10878787173485114),(5115401747245761,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12628732145718017),(-8159090380113836,-5439393586742557),(0,1076360310941548)]

def ruleR03RRLLRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) (.branch (0,0) .done .done) .done)) .done)

theorem geometryR03RRLLRLLRRL : EfficientHigh.check ruleR03RRLLRLLRRL boxR03RRLLRLLRRL = true := by decide +kernel

theorem areaR03RRLLRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLLRLLRRL boxR03RRLLRLLRRL).symm.trans geometryR03RRLLRLLRRL) hit

def boxR03RRLLRLLRRR : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(13264195785053325,14148475504056880),(-16318180760227671,-10878787173485114),(5115401747245761,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12628732145718017),(-8159090380113836,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR03RRLLRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR03RRLLRLLRRR : EfficientHigh.check ruleR03RRLLRLLRRR boxR03RRLLRLLRRR = true := by decide +kernel

theorem areaR03RRLLRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLLRLLRRR boxR03RRLLRLLRRR).symm.trans geometryR03RRLLRLLRRR) hit

theorem areaR03RRLLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLLRLLRR 8 hit with left | right
  · exact areaR03RRLLRLLRRL p w left
  · exact areaR03RRLLRLLRRR p w right

theorem areaR03RRLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLLRLLR 2 hit with left | right
  · exact areaR03RRLLRLLRL p w left
  · exact areaR03RRLLRLLRR p w right

theorem areaR03RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLLRLL 4 hit with left | right
  · exact areaR03RRLLRLLL p w left
  · exact areaR03RRLLRLLR p w right

def boxR03RRLLRLR : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(1619921006959134,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12628732145718017),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR03RRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RRLLRLR : EfficientHigh.check ruleR03RRLLRLR boxR03RRLLRLR = true := by decide +kernel

theorem areaR03RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLLRLR boxR03RRLLRLR).symm.trans geometryR03RRLLRLR) hit

theorem areaR03RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLLRL 8 hit with left | right
  · exact areaR03RRLLRLL p w left
  · exact areaR03RRLLRLR p w right

def boxR03RRLLRR : Box := [(15327515129394953,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(1619921006959134,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12628732145718017),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03RRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03RRLLRR : EfficientHigh.check ruleR03RRLLRR boxR03RRLLRR = true := by decide +kernel

theorem areaR03RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLLRR boxR03RRLLRR).symm.trans geometryR03RRLLRR) hit

theorem areaR03RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLLR 0 hit with left | right
  · exact areaR03RRLLRL p w left
  · exact areaR03RRLLRR p w right

theorem areaR03RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLL 2 hit with left | right
  · exact areaR03RRLLL p w left
  · exact areaR03RRLLR p w right

def boxR03RRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(1619921006959134,8610882487532388),(-16318180760227671,-10878787173485114),(12628732145718017,16646581803903646),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03RRLR : EfficientHigh.check ruleR03RRLR boxR03RRLR = true := by decide +kernel

theorem areaR03RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLR boxR03RRLR).symm.trans geometryR03RRLR) hit

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRL 6 hit with left | right
  · exact areaR03RRLL p w left
  · exact areaR03RRLR p w right

def boxR03RRR : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(1619921006959134,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16646581803903646),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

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

theorem source_R03 : stationaryView.lookup (270,17846,12,0) = some boxR03 := by native_decide

def boxR04 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(3979049886387936,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,14022271610928045),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-16318180760227671),(3979049886387936,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,14022271610928045),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(3979049886387936,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,14022271610928045),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(3979049886387936,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,14022271610928045),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(3979049886387936,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,14022271610928045),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(3979049886387936,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,14022271610928045),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit

def boxR04RRR : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(3979049886387936,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,14022271610928045),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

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

theorem source_R04 : stationaryView.lookup (270,17846,13,0) = some boxR04 := by native_decide

def boxR05 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(3098433309074478,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,14381803696956227),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (270,17846,15,0) = some boxR05 := by native_decide

def boxR06 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06RRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06RRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06RRLLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,12379916066049770),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06RRLLL : EfficientHigh.check ruleR06RRLLL boxR06RRLLL = true := by decide +kernel

theorem areaR06RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLL boxR06RRLLL).symm.trans geometryR06RRLLL) hit

def boxR06RRLLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06RRLLRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06RRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RRLLRL : EfficientHigh.check ruleR06RRLLRL boxR06RRLLRL = true := by decide +kernel

theorem areaR06RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRL boxR06RRLLRL).symm.trans geometryR06RRLLRL) hit

def boxR06RRLLRR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06RRLLRRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR06RRLLRRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR06RRLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06RRLLRRLL : EfficientHigh.check ruleR06RRLLRRLL boxR06RRLLRRLL = true := by decide +kernel

theorem areaR06RRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRRLL boxR06RRLLRRLL).symm.trans geometryR06RRLLRRLL) hit

def boxR06RRLLRRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR06RRLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 12]⟩,(.rotate 2 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR06RRLLRRLR : EfficientHigh.check ruleR06RRLLRRLR boxR06RRLLRRLR = true := by decide +kernel

theorem areaR06RRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRRLR boxR06RRLLRRLR).symm.trans geometryR06RRLLRRLR) hit

theorem areaR06RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLRRL 6 hit with left | right
  · exact areaR06RRLLRRLL p w left
  · exact areaR06RRLLRRLR p w right

def boxR06RRLLRRR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done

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

def boxR06RRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06RRLRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,12379916066049770),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06RRLRL : EfficientHigh.check ruleR06RRLRL boxR06RRLRL = true := by decide +kernel

theorem areaR06RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLRL boxR06RRLRL).symm.trans geometryR06RRLRL) hit

def boxR06RRLRR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06RRLRRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06RRLRRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR06RRLRRLLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR06RRLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06RRLRRLLL : EfficientHigh.check ruleR06RRLRRLLL boxR06RRLRRLLL = true := by decide +kernel

theorem areaR06RRLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLRRLLL boxR06RRLRRLLL).symm.trans geometryR06RRLRRLLL) hit

def boxR06RRLRRLLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR06RRLRRLLRL : Box := [(14148475504056880,15327515129394953),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR06RRLRRLLRLL : Box := [(14148475504056880,15327515129394953),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,1076360310941548)]

def ruleR06RRLRRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLRRLLRLL : EfficientHigh.check ruleR06RRLRRLLRLL boxR06RRLRRLLRLL = true := by decide +kernel

theorem areaR06RRLRRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLRRLLRLL boxR06RRLRRLLRLL).symm.trans geometryR06RRLRRLLRLL) hit

def boxR06RRLRRLLRLR : Box := [(14148475504056880,15327515129394953),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR06RRLRRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RRLRRLLRLR : EfficientHigh.check ruleR06RRLRRLLRLR boxR06RRLRRLLRLR = true := by decide +kernel

theorem areaR06RRLRRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLRRLLRLR boxR06RRLRRLLRLR).symm.trans geometryR06RRLRRLLRLR) hit

theorem areaR06RRLRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLRRLLRL 8 hit with left | right
  · exact areaR06RRLRRLLRLL p w left
  · exact areaR06RRLRRLLRLR p w right

def boxR06RRLRRLLRR : Box := [(15327515129394953,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR06RRLRRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06RRLRRLLRR : EfficientHigh.check ruleR06RRLRRLLRR boxR06RRLRRLLRR = true := by decide +kernel

theorem areaR06RRLRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLRRLLRR boxR06RRLRRLLRR).symm.trans geometryR06RRLRRLLRR) hit

theorem areaR06RRLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLRRLLR 0 hit with left | right
  · exact areaR06RRLRRLLRL p w left
  · exact areaR06RRLRRLLRR p w right

theorem areaR06RRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLRRLL 6 hit with left | right
  · exact areaR06RRLRRLLL p w left
  · exact areaR06RRLRRLLR p w right

def boxR06RRLRRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06RRLRRLR : EfficientHigh.check ruleR06RRLRRLR boxR06RRLRRLR = true := by decide +kernel

theorem areaR06RRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLRRLR boxR06RRLRRLR).symm.trans geometryR06RRLRRLR) hit

theorem areaR06RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLRRL 8 hit with left | right
  · exact areaR06RRLRRLL p w left
  · exact areaR06RRLRRLR p w right

def boxR06RRLRRR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06RRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (2,1) (.branch (1,1) .done .done) .done) .done)

theorem geometryR06RRLRRR : EfficientHigh.check ruleR06RRLRRR boxR06RRLRRR = true := by decide +kernel

theorem areaR06RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLRRR boxR06RRLRRR).symm.trans geometryR06RRLRRR) hit

theorem areaR06RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLRR 4 hit with left | right
  · exact areaR06RRLRRL p w left
  · exact areaR06RRLRRR p w right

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

def boxR06RRR : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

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

theorem source_R06 : stationaryView.lookup (270,17846,16,0) = some boxR06 := by native_decide

def boxR07 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07RRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07RRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR07RRLL : FullHigh.Rule := .corner [⟨⟨52278939939048192,[2, 1, 11, 4, 7, 12, 9]⟩,.terminal⟩,⟨⟨19778654098879744,[12, 9, 2, 5, 1, 11, 4]⟩,.terminal⟩] (.branch (2,1) (.branch (0,0) (.branch (1,0) .done .done) .done) .done)

theorem geometryR07RRLL : EfficientHigh.check ruleR07RRLL boxR07RRLL = true := by decide +kernel

theorem areaR07RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLL boxR07RRLL).symm.trans geometryR07RRLL) hit

def boxR07RRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07RRLRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,12379916066049770),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR07RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07RRLRL : EfficientHigh.check ruleR07RRLRL boxR07RRLRL = true := by decide +kernel

theorem areaR07RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLRL boxR07RRLRL).symm.trans geometryR07RRLRL) hit

def boxR07RRLRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07RRLRRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07RRLRRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR07RRLRRLLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR07RRLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07RRLRRLLL : EfficientHigh.check ruleR07RRLRRLLL boxR07RRLRRLLL = true := by decide +kernel

theorem areaR07RRLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLRRLLL boxR07RRLRRLLL).symm.trans geometryR07RRLRRLLL) hit

def boxR07RRLRRLLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR07RRLRRLLR : FullHigh.Rule := .corner [⟨⟨52264461113813760,[2, 1, 11, 4, 7, 12, 9]⟩,.terminal⟩,⟨⟨19793132924114176,[12, 9, 2, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07RRLRRLLR : EfficientHigh.check ruleR07RRLRRLLR boxR07RRLRRLLR = true := by decide +kernel

theorem areaR07RRLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLRRLLR boxR07RRLRRLLR).symm.trans geometryR07RRLRRLLR) hit

theorem areaR07RRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLRRLL 6 hit with left | right
  · exact areaR07RRLRRLLL p w left
  · exact areaR07RRLRRLLR p w right

def boxR07RRLRRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR07RRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 1 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR07RRLRRLR : EfficientHigh.check ruleR07RRLRRLR boxR07RRLRRLR = true := by decide +kernel

theorem areaR07RRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLRRLR boxR07RRLRRLR).symm.trans geometryR07RRLRRLR) hit

theorem areaR07RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLRRL 8 hit with left | right
  · exact areaR07RRLRRLL p w left
  · exact areaR07RRLRRLR p w right

def boxR07RRLRRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07RRLRRRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR07RRLRRRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR07RRLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07RRLRRRLL : EfficientHigh.check ruleR07RRLRRRLL boxR07RRLRRRLL = true := by decide +kernel

theorem areaR07RRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLRRRLL boxR07RRLRRRLL).symm.trans geometryR07RRLRRRLL) hit

def boxR07RRLRRRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR07RRLRRRLRL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR07RRLRRRLRLL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,13264195785053325),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR07RRLRRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07RRLRRRLRLL : EfficientHigh.check ruleR07RRLRRRLRLL boxR07RRLRRRLRLL = true := by decide +kernel

theorem areaR07RRLRRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLRRRLRLL boxR07RRLRRRLRLL).symm.trans geometryR07RRLRRRLRLL) hit

def boxR07RRLRRRLRLR : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(13264195785053325,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR07RRLRRRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (1,3) .done (.branch (1,0) .done .done)))

theorem geometryR07RRLRRRLRLR : EfficientHigh.check ruleR07RRLRRRLRLR boxR07RRLRRRLRLR = true := by decide +kernel

theorem areaR07RRLRRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRRRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLRRRLRLR boxR07RRLRRRLRLR).symm.trans geometryR07RRLRRRLRLR) hit

theorem areaR07RRLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLRRRLRL 2 hit with left | right
  · exact areaR07RRLRRRLRLL p w left
  · exact areaR07RRLRRRLRLR p w right

def boxR07RRLRRRLRR : Box := [(15327515129394953,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR07RRLRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07RRLRRRLRR : EfficientHigh.check ruleR07RRLRRRLRR boxR07RRLRRRLRR = true := by decide +kernel

theorem areaR07RRLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLRRRLRR boxR07RRLRRRLRR).symm.trans geometryR07RRLRRRLRR) hit

theorem areaR07RRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLRRRLR 0 hit with left | right
  · exact areaR07RRLRRRLRL p w left
  · exact areaR07RRLRRRLRR p w right

theorem areaR07RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLRRRL 6 hit with left | right
  · exact areaR07RRLRRRLL p w left
  · exact areaR07RRLRRRLR p w right

def boxR07RRLRRRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR07RRLRRRRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR07RRLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07RRLRRRRL : EfficientHigh.check ruleR07RRLRRRRL boxR07RRLRRRRL = true := by decide +kernel

theorem areaR07RRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLRRRRL boxR07RRLRRRRL).symm.trans geometryR07RRLRRRRL) hit

def boxR07RRLRRRRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR07RRLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 1 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR07RRLRRRRR : EfficientHigh.check ruleR07RRLRRRRR boxR07RRLRRRRR = true := by decide +kernel

theorem areaR07RRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLRRRRR boxR07RRLRRRRR).symm.trans geometryR07RRLRRRRR) hit

theorem areaR07RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLRRRR 6 hit with left | right
  · exact areaR07RRLRRRRL p w left
  · exact areaR07RRLRRRRR p w right

theorem areaR07RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLRRR 8 hit with left | right
  · exact areaR07RRLRRRL p w left
  · exact areaR07RRLRRRR p w right

theorem areaR07RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLRR 4 hit with left | right
  · exact areaR07RRLRRL p w left
  · exact areaR07RRLRRR p w right

theorem areaR07RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLR 2 hit with left | right
  · exact areaR07RRLRL p w left
  · exact areaR07RRLRR p w right

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRL 4 hit with left | right
  · exact areaR07RRLL p w left
  · exact areaR07RRLR p w right

def boxR07RRR : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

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

theorem source_R07 : stationaryView.lookup (270,17846,19,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-10878787173485114,-5439393586742557),(954322849102973,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16646581803903646),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done (.branch (1,3) (.branch (0,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done) .done))) .done)

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (270,17846,22,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-10878787173485114,-5439393586742557),(1979228993869858,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15298446188984887),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (270,17846,24,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-5439393586742557,0),(556558444830147,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15298444747833006),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-5439393586742557,0),(556558444830147,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15298444747833006),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(556558444830147,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15298444747833006),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(556558444830147,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15298444747833006),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit

def boxR10RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,0),(556558444830147,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15298444747833006),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10RRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,0),(556558444830147,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15298444747833006),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10RRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,0),(556558444830147,4583720466181267),(-16318180760227671,-10878787173485114),(8610882487532388,15298444747833006),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RRLL : EfficientHigh.check ruleR10RRLL boxR10RRLL = true := by decide +kernel

theorem areaR10RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLL boxR10RRLL).symm.trans geometryR10RRLL) hit

def boxR10RRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,0),(4583720466181267,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15298444747833006),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10RRLR : EfficientHigh.check ruleR10RRLR boxR10RRLR = true := by decide +kernel

theorem areaR10RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLR boxR10RRLR).symm.trans geometryR10RRLR) hit

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRL 4 hit with left | right
  · exact areaR10RRLL p w left
  · exact areaR10RRLR p w right

def boxR10RRR : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,0),(556558444830147,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15298444747833006),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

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

theorem source_R10 : stationaryView.lookup (270,17846,26,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit

def boxR11RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11RRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11RRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11RRLL : EfficientHigh.check ruleR11RRLL boxR11RRLL = true := by decide +kernel

theorem areaR11RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLL boxR11RRLL).symm.trans geometryR11RRLL) hit

def boxR11RRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11RRLRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,12379916066049770),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11RRLRL : EfficientHigh.check ruleR11RRLRL boxR11RRLRL = true := by decide +kernel

theorem areaR11RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRL boxR11RRLRL).symm.trans geometryR11RRLRL) hit

def boxR11RRLRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11RRLRRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11RRLRRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR11RRLRRLLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR11RRLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR11RRLRRLLL : EfficientHigh.check ruleR11RRLRRLLL boxR11RRLRRLLL = true := by decide +kernel

theorem areaR11RRLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRRLLL boxR11RRLRRLLL).symm.trans geometryR11RRLRRLLL) hit

def boxR11RRLRRLLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR11RRLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR11RRLRRLLR : EfficientHigh.check ruleR11RRLRRLLR boxR11RRLRRLLR = true := by decide +kernel

theorem areaR11RRLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRRLLR boxR11RRLRRLLR).symm.trans geometryR11RRLRRLLR) hit

theorem areaR11RRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLRRLL 6 hit with left | right
  · exact areaR11RRLRRLLL p w left
  · exact areaR11RRLRRLLR p w right

def boxR11RRLRRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR11RRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11RRLRRLR : EfficientHigh.check ruleR11RRLRRLR boxR11RRLRRLR = true := by decide +kernel

theorem areaR11RRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRRLR boxR11RRLRRLR).symm.trans geometryR11RRLRRLR) hit

theorem areaR11RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLRRL 8 hit with left | right
  · exact areaR11RRLRRLL p w left
  · exact areaR11RRLRRLR p w right

def boxR11RRLRRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11RRLRRRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR11RRLRRRLL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR11RRLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR11RRLRRRLL : EfficientHigh.check ruleR11RRLRRRLL boxR11RRLRRRLL = true := by decide +kernel

theorem areaR11RRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRRRLL boxR11RRLRRRLL).symm.trans geometryR11RRLRRRLL) hit

def boxR11RRLRRRLR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR11RRLRRRLRL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR11RRLRRRLRLL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(12379916066049770,13264195785053325),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR11RRLRRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11RRLRRRLRLL : EfficientHigh.check ruleR11RRLRRRLRLL boxR11RRLRRRLRLL = true := by decide +kernel

theorem areaR11RRLRRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRRRLRLL boxR11RRLRRRLRLL).symm.trans geometryR11RRLRRRLRLL) hit

def boxR11RRLRRRLRLR : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(13264195785053325,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR11RRLRRRLRLRL : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(13264195785053325,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,1076360310941548)]

def ruleR11RRLRRRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR11RRLRRRLRLRL : EfficientHigh.check ruleR11RRLRRRLRLRL boxR11RRLRRRLRLRL = true := by decide +kernel

theorem areaR11RRLRRRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRRRLRLRL boxR11RRLRRRLRLRL).symm.trans geometryR11RRLRRRLRLRL) hit

def boxR11RRLRRRLRLRR : Box := [(14148475504056880,15327515129394953),(113187804032455044,127336279536511924),(13264195785053325,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR11RRLRRRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR11RRLRRRLRLRR : EfficientHigh.check ruleR11RRLRRRLRLRR boxR11RRLRRRLRLRR = true := by decide +kernel

theorem areaR11RRLRRRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRRRLRLRR boxR11RRLRRRLRLRR).symm.trans geometryR11RRLRRRLRLRR) hit

theorem areaR11RRLRRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLRRRLRLR 8 hit with left | right
  · exact areaR11RRLRRRLRLRL p w left
  · exact areaR11RRLRRRLRLRR p w right

theorem areaR11RRLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLRRRLRL 2 hit with left | right
  · exact areaR11RRLRRRLRLL p w left
  · exact areaR11RRLRRRLRLR p w right

def boxR11RRLRRRLRR : Box := [(15327515129394953,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR11RRLRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11RRLRRRLRR : EfficientHigh.check ruleR11RRLRRRLRR boxR11RRLRRRLRR = true := by decide +kernel

theorem areaR11RRLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRRRLRR boxR11RRLRRRLRR).symm.trans geometryR11RRLRRRLRR) hit

theorem areaR11RRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLRRRLR 0 hit with left | right
  · exact areaR11RRLRRRLRL p w left
  · exact areaR11RRLRRRLRR p w right

theorem areaR11RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLRRRL 6 hit with left | right
  · exact areaR11RRLRRRLL p w left
  · exact areaR11RRLRRRLR p w right

def boxR11RRLRRRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR11RRLRRRRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR11RRLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR11RRLRRRRL : EfficientHigh.check ruleR11RRLRRRRL boxR11RRLRRRRL = true := by decide +kernel

theorem areaR11RRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRRRRL boxR11RRLRRRRL).symm.trans geometryR11RRLRRRRL) hit

def boxR11RRLRRRRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR11RRLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR11RRLRRRRR : EfficientHigh.check ruleR11RRLRRRRR boxR11RRLRRRRR = true := by decide +kernel

theorem areaR11RRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRRRRR boxR11RRLRRRRR).symm.trans geometryR11RRLRRRRR) hit

theorem areaR11RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLRRRR 6 hit with left | right
  · exact areaR11RRLRRRRL p w left
  · exact areaR11RRLRRRRR p w right

theorem areaR11RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLRRR 8 hit with left | right
  · exact areaR11RRLRRRL p w left
  · exact areaR11RRLRRRR p w right

theorem areaR11RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLRR 4 hit with left | right
  · exact areaR11RRLRRL p w left
  · exact areaR11RRLRRR p w right

theorem areaR11RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLR 2 hit with left | right
  · exact areaR11RRLRL p w left
  · exact areaR11RRLRR p w right

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRL 4 hit with left | right
  · exact areaR11RRLL p w left
  · exact areaR11RRLR p w right

def boxR11RRR : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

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

theorem source_R11 : stationaryView.lookup (270,17846,27,0) = some boxR11 := by native_decide

def boxR12 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RRLLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,12379916066049770),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RRLLL : EfficientHigh.check ruleR12RRLLL boxR12RRLLL = true := by decide +kernel

theorem areaR12RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLL boxR12RRLLL).symm.trans geometryR12RRLLL) hit

def boxR12RRLLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RRLLRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12RRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RRLLRL : EfficientHigh.check ruleR12RRLLRL boxR12RRLLRL = true := by decide +kernel

theorem areaR12RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRL boxR12RRLLRL).symm.trans geometryR12RRLLRL) hit

def boxR12RRLLRR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RRLLRRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR12RRLLRRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR12RRLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR12RRLLRRLL : EfficientHigh.check ruleR12RRLLRRLL boxR12RRLLRRLL = true := by decide +kernel

theorem areaR12RRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRRLL boxR12RRLLRRLL).symm.trans geometryR12RRLLRRLL) hit

def boxR12RRLLRRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR12RRLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12RRLLRRLR : EfficientHigh.check ruleR12RRLLRRLR boxR12RRLLRRLR = true := by decide +kernel

theorem areaR12RRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRRLR boxR12RRLLRRLR).symm.trans geometryR12RRLLRRLR) hit

theorem areaR12RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLLRRL 6 hit with left | right
  · exact areaR12RRLLRRLL p w left
  · exact areaR12RRLLRRLR p w right

def boxR12RRLLRRR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR12RRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12RRLLRRR : EfficientHigh.check ruleR12RRLLRRR boxR12RRLLRRR = true := by decide +kernel

theorem areaR12RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRRR boxR12RRLLRRR).symm.trans geometryR12RRLLRRR) hit

theorem areaR12RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLLRR 8 hit with left | right
  · exact areaR12RRLLRRL p w left
  · exact areaR12RRLLRRR p w right

theorem areaR12RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLLR 4 hit with left | right
  · exact areaR12RRLLRL p w left
  · exact areaR12RRLLRR p w right

theorem areaR12RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLL 2 hit with left | right
  · exact areaR12RRLLL p w left
  · exact areaR12RRLLR p w right

def boxR12RRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RRLRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(10611356628042660,12379916066049770),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RRLRL : EfficientHigh.check ruleR12RRLRL boxR12RRLRL = true := by decide +kernel

theorem areaR12RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRL boxR12RRLRL).symm.trans geometryR12RRLRL) hit

def boxR12RRLRR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RRLRRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RRLRRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR12RRLRRLLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR12RRLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12RRLRRLLL : EfficientHigh.check ruleR12RRLRRLLL boxR12RRLRRLLL = true := by decide +kernel

theorem areaR12RRLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRRLLL boxR12RRLRRLLL).symm.trans geometryR12RRLRRLLL) hit

def boxR12RRLRRLLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR12RRLRRLLR : FullHigh.Rule := .corner [⟨⟨30779622852163840,[12, 9, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨41277971185764096,[9, 2, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12RRLRRLLR : EfficientHigh.check ruleR12RRLRRLLR boxR12RRLRRLLR = true := by decide +kernel

theorem areaR12RRLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRRLLR boxR12RRLRRLLR).symm.trans geometryR12RRLRRLLR) hit

theorem areaR12RRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLRRLL 6 hit with left | right
  · exact areaR12RRLRRLLL p w left
  · exact areaR12RRLRRLLR p w right

def boxR12RRLRRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR12RRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12RRLRRLR : EfficientHigh.check ruleR12RRLRRLR boxR12RRLRRLR = true := by decide +kernel

theorem areaR12RRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRRLR boxR12RRLRRLR).symm.trans geometryR12RRLRRLR) hit

theorem areaR12RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLRRL 8 hit with left | right
  · exact areaR12RRLRRLL p w left
  · exact areaR12RRLRRLR p w right

def boxR12RRLRRR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RRLRRRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR12RRLRRRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR12RRLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12RRLRRRLL : EfficientHigh.check ruleR12RRLRRRLL boxR12RRLRRRLL = true := by decide +kernel

theorem areaR12RRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRRRLL boxR12RRLRRRLL).symm.trans geometryR12RRLRRRLL) hit

def boxR12RRLRRRLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR12RRLRRRLRL : Box := [(14148475504056880,15327515129394953),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR12RRLRRRLRLL : Box := [(14148475504056880,15327515129394953),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,1076360310941548)]

def boxR12RRLRRRLRLLL : Box := [(14148475504056880,15327515129394953),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,538180155470774)]

def boxR12RRLRRRLRLLLL : Box := [(14148475504056880,15327515129394953),(127336279536511924,134410517288540364),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,538180155470774)]

def ruleR12RRLRRRLRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 6, 4, 0]⟩,(.rotate 6 .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR12RRLRRRLRLLLL : EfficientHigh.check ruleR12RRLRRRLRLLLL boxR12RRLRRRLRLLLL = true := by decide +kernel

theorem areaR12RRLRRRLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRRLRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRRRLRLLLL boxR12RRLRRRLRLLLL).symm.trans geometryR12RRLRRRLRLLLL) hit

def boxR12RRLRRRLRLLLR : Box := [(14148475504056880,15327515129394953),(134410517288540364,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,538180155470774)]

def ruleR12RRLRRRLRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RRLRRRLRLLLR : EfficientHigh.check ruleR12RRLRRRLRLLLR boxR12RRLRRRLRLLLR = true := by decide +kernel

theorem areaR12RRLRRRLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRRLRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRRRLRLLLR boxR12RRLRRRLRLLLR).symm.trans geometryR12RRLRRRLRLLLR) hit

theorem areaR12RRLRRRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRRLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLRRRLRLLL 1 hit with left | right
  · exact areaR12RRLRRRLRLLLL p w left
  · exact areaR12RRLRRRLRLLLR p w right

def boxR12RRLRRRLRLLR : Box := [(14148475504056880,15327515129394953),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(538180155470774,1076360310941548)]

def boxR12RRLRRRLRLLRL : Box := [(14148475504056880,15327515129394953),(127336279536511924,134410517288540364),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(538180155470774,1076360310941548)]

def ruleR12RRLRRRLRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done .done)) .done))

theorem geometryR12RRLRRRLRLLRL : EfficientHigh.check ruleR12RRLRRRLRLLRL boxR12RRLRRRLRLLRL = true := by decide +kernel

theorem areaR12RRLRRRLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRRLRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRRRLRLLRL boxR12RRLRRRLRLLRL).symm.trans geometryR12RRLRRRLRLLRL) hit

def boxR12RRLRRRLRLLRR : Box := [(14148475504056880,15327515129394953),(134410517288540364,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(538180155470774,1076360310941548)]

def ruleR12RRLRRRLRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RRLRRRLRLLRR : EfficientHigh.check ruleR12RRLRRRLRLLRR boxR12RRLRRRLRLLRR = true := by decide +kernel

theorem areaR12RRLRRRLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRRLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRRRLRLLRR boxR12RRLRRRLRLLRR).symm.trans geometryR12RRLRRRLRLLRR) hit

theorem areaR12RRLRRRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRRLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLRRRLRLLR 1 hit with left | right
  · exact areaR12RRLRRRLRLLRL p w left
  · exact areaR12RRLRRRLRLLRR p w right

theorem areaR12RRLRRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLRRRLRLL 8 hit with left | right
  · exact areaR12RRLRRRLRLLL p w left
  · exact areaR12RRLRRRLRLLR p w right

def boxR12RRLRRRLRLR : Box := [(14148475504056880,15327515129394953),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR12RRLRRRLRLRL : Box := [(14148475504056880,15327515129394953),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(1076360310941548,1614540466412322)]

def boxR12RRLRRRLRLRLL : Box := [(14148475504056880,15327515129394953),(127336279536511924,134410517288540364),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(1076360310941548,1614540466412322)]

def ruleR12RRLRRRLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 6, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RRLRRRLRLRLL : EfficientHigh.check ruleR12RRLRRRLRLRLL boxR12RRLRRRLRLRLL = true := by decide +kernel

theorem areaR12RRLRRRLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRRLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRRRLRLRLL boxR12RRLRRRLRLRLL).symm.trans geometryR12RRLRRRLRLRLL) hit

def boxR12RRLRRRLRLRLR : Box := [(14148475504056880,15327515129394953),(134410517288540364,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(1076360310941548,1614540466412322)]

def ruleR12RRLRRRLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12RRLRRRLRLRLR : EfficientHigh.check ruleR12RRLRRRLRLRLR boxR12RRLRRRLRLRLR = true := by decide +kernel

theorem areaR12RRLRRRLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRRLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRRRLRLRLR boxR12RRLRRRLRLRLR).symm.trans geometryR12RRLRRRLRLRLR) hit

theorem areaR12RRLRRRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRRLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLRRRLRLRL 1 hit with left | right
  · exact areaR12RRLRRRLRLRLL p w left
  · exact areaR12RRLRRRLRLRLR p w right

def boxR12RRLRRRLRLRR : Box := [(14148475504056880,15327515129394953),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(1614540466412322,2152720621883097)]

def boxR12RRLRRRLRLRRL : Box := [(14148475504056880,15327515129394953),(127336279536511924,134410517288540364),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(1614540466412322,2152720621883097)]

def ruleR12RRLRRRLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 6, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RRLRRRLRLRRL : EfficientHigh.check ruleR12RRLRRRLRLRRL boxR12RRLRRRLRLRRL = true := by decide +kernel

theorem areaR12RRLRRRLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRRLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRRRLRLRRL boxR12RRLRRRLRLRRL).symm.trans geometryR12RRLRRRLRLRRL) hit

def boxR12RRLRRRLRLRRR : Box := [(14148475504056880,15327515129394953),(134410517288540364,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(1614540466412322,2152720621883097)]

def ruleR12RRLRRRLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12RRLRRRLRLRRR : EfficientHigh.check ruleR12RRLRRRLRLRRR boxR12RRLRRRLRLRRR = true := by decide +kernel

theorem areaR12RRLRRRLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRRLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRRRLRLRRR boxR12RRLRRRLRLRRR).symm.trans geometryR12RRLRRRLRLRRR) hit

theorem areaR12RRLRRRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRRLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLRRRLRLRR 1 hit with left | right
  · exact areaR12RRLRRRLRLRRL p w left
  · exact areaR12RRLRRRLRLRRR p w right

theorem areaR12RRLRRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLRRRLRLR 8 hit with left | right
  · exact areaR12RRLRRRLRLRL p w left
  · exact areaR12RRLRRRLRLRR p w right

theorem areaR12RRLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLRRRLRL 8 hit with left | right
  · exact areaR12RRLRRRLRLL p w left
  · exact areaR12RRLRRRLRLR p w right

def boxR12RRLRRRLRR : Box := [(15327515129394953,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR12RRLRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RRLRRRLRR : EfficientHigh.check ruleR12RRLRRRLRR boxR12RRLRRRLRR = true := by decide +kernel

theorem areaR12RRLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRRRLRR boxR12RRLRRRLRR).symm.trans geometryR12RRLRRRLRR) hit

theorem areaR12RRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLRRRLR 0 hit with left | right
  · exact areaR12RRLRRRLRL p w left
  · exact areaR12RRLRRRLRR p w right

theorem areaR12RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLRRRL 6 hit with left | right
  · exact areaR12RRLRRRLL p w left
  · exact areaR12RRLRRRLR p w right

def boxR12RRLRRRR : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR12RRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,1) (.branch (0,1) .done .done) .done)) .done))

theorem geometryR12RRLRRRR : EfficientHigh.check ruleR12RRLRRRR boxR12RRLRRRR = true := by decide +kernel

theorem areaR12RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRRRR boxR12RRLRRRR).symm.trans geometryR12RRLRRRR) hit

theorem areaR12RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLRRR 8 hit with left | right
  · exact areaR12RRLRRRL p w left
  · exact areaR12RRLRRRR p w right

theorem areaR12RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLRR 4 hit with left | right
  · exact areaR12RRLRRL p w left
  · exact areaR12RRLRRR p w right

theorem areaR12RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLR 2 hit with left | right
  · exact areaR12RRLRL p w left
  · exact areaR12RRLRR p w right

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRL 4 hit with left | right
  · exact areaR12RRLL p w left
  · exact areaR12RRLR p w right

def boxR12RRR : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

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

theorem source_R12 : stationaryView.lookup (270,17846,29,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,7981238907373332),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,3537118876014220),(-21757574346970227,-16318180760227671),(0,7981238907373332),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(0,7981238907373332),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(0,7981238907373332),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RLL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(0,7981238907373332),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit

def boxR13RLR : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7981238907373332),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RLRL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7981238907373332),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RLRLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7981238907373332),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RLRLLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7981238907373332),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR13RLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRLLL : EfficientHigh.check ruleR13RLRLLL boxR13RLRLLL = true := by decide +kernel

theorem areaR13RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRLLL boxR13RLRLLL).symm.trans geometryR13RLRLLL) hit

def boxR13RLRLLR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7981238907373332),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR13RLRLLRL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7981238907373332),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR13RLRLLRLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,3990619453686666),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR13RLRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRLLRLL : EfficientHigh.check ruleR13RLRLLRLL boxR13RLRLLRLL = true := by decide +kernel

theorem areaR13RLRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRLLRLL boxR13RLRLLRLL).symm.trans geometryR13RLRLLRLL) hit

def boxR13RLRLLRLR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(3990619453686666,7981238907373332),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR13RLRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RLRLLRLR : EfficientHigh.check ruleR13RLRLLRLR boxR13RLRLLRLR = true := by decide +kernel

theorem areaR13RLRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRLLRLR boxR13RLRLLRLR).symm.trans geometryR13RLRLLRLR) hit

theorem areaR13RLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRLLRL 4 hit with left | right
  · exact areaR13RLRLLRLL p w left
  · exact areaR13RLRLLRLR p w right

def boxR13RLRLLRR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7981238907373332),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR13RLRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRLLRR : EfficientHigh.check ruleR13RLRLLRR boxR13RLRLLRR = true := by decide +kernel

theorem areaR13RLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRLLRR boxR13RLRLLRR).symm.trans geometryR13RLRLLRR) hit

theorem areaR13RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRLLR 8 hit with left | right
  · exact areaR13RLRLLRL p w left
  · exact areaR13RLRLLRR p w right

theorem areaR13RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRLL 7 hit with left | right
  · exact areaR13RLRLLL p w left
  · exact areaR13RLRLLR p w right

def boxR13RLRLR : Box := [(10611356628042660,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7981238907373332),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRLR : EfficientHigh.check ruleR13RLRLR boxR13RLRLR = true := by decide +kernel

theorem areaR13RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRLR boxR13RLRLR).symm.trans geometryR13RLRLR) hit

theorem areaR13RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRL 0 hit with left | right
  · exact areaR13RLRLL p w left
  · exact areaR13RLRLR p w right

def boxR13RLRR : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7981238907373332),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RLRRL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7981238907373332),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RLRRLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7981238907373332),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR13RLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRRLL : EfficientHigh.check ruleR13RLRRLL boxR13RLRRLL = true := by decide +kernel

theorem areaR13RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRLL boxR13RLRRLL).symm.trans geometryR13RLRRLL) hit

def boxR13RLRRLR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7981238907373332),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR13RLRRLRL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7981238907373332),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR13RLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13RLRRLRL : EfficientHigh.check ruleR13RLRRLRL boxR13RLRRLRL = true := by decide +kernel

theorem areaR13RLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRLRL boxR13RLRRLRL).symm.trans geometryR13RLRRLRL) hit

def boxR13RLRRLRR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7981238907373332),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR13RLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRRLRR : EfficientHigh.check ruleR13RLRRLRR boxR13RLRRLRR = true := by decide +kernel

theorem areaR13RLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRLRR boxR13RLRRLRR).symm.trans geometryR13RLRRLRR) hit

theorem areaR13RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRRLR 8 hit with left | right
  · exact areaR13RLRRLRL p w left
  · exact areaR13RLRRLRR p w right

theorem areaR13RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRRL 7 hit with left | right
  · exact areaR13RLRRLL p w left
  · exact areaR13RLRRLR p w right

def boxR13RLRRR : Box := [(10611356628042660,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7981238907373332),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRRR : EfficientHigh.check ruleR13RLRRR boxR13RLRRR = true := by decide +kernel

theorem areaR13RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRR boxR13RLRRR).symm.trans geometryR13RLRRR) hit

theorem areaR13RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRR 0 hit with left | right
  · exact areaR13RLRRL p w left
  · exact areaR13RLRRR p w right

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLR 6 hit with left | right
  · exact areaR13RLRL p w left
  · exact areaR13RLRR p w right

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(0,7981238907373332),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 0 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (270,17854,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,6481045195787917),(-21757574346970227,-16318180760227671),(448842429806610,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨54427998748371968,[9, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨17629595289555968,[9, 2, 8, 1, 4]⟩,.terminal⟩] (.branch (1,0) .done (.branch (2,0) .done (.branch (0,1) (.branch (0,0) (.branch (0,3) .done .done) .done) .done)))

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (270,17854,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-16318180760227671,-10878787173485114),(1872926028265405,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,3537118876014220),(-16318180760227671,-10878787173485114),(1872926028265405,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(1872926028265405,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(1872926028265405,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RLL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(3537118876014220,5305678314021330),(-16318180760227671,-10878787173485114),(1872926028265405,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit

def boxR15RLR : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(1872926028265405,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RLRL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(1872926028265405,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12146578210763612),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RLRLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(1872926028265405,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12146578210763612),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RLRLLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(1872926028265405,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12146578210763612),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR15RLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRLLL : EfficientHigh.check ruleR15RLRLLL boxR15RLRLLL = true := by decide +kernel

theorem areaR15RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLLL boxR15RLRLLL).symm.trans geometryR15RLRLLL) hit

def boxR15RLRLLR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(1872926028265405,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12146578210763612),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR15RLRLLRL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(1872926028265405,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12146578210763612),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR15RLRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRLLRL : EfficientHigh.check ruleR15RLRLLRL boxR15RLRLLRL = true := by decide +kernel

theorem areaR15RLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLLRL boxR15RLRLLRL).symm.trans geometryR15RLRLLRL) hit

def boxR15RLRLLRR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(1872926028265405,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12146578210763612),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15RLRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRLLRR : EfficientHigh.check ruleR15RLRLLRR boxR15RLRLLRR = true := by decide +kernel

theorem areaR15RLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLLRR boxR15RLRLLRR).symm.trans geometryR15RLRLLRR) hit

theorem areaR15RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRLLR 8 hit with left | right
  · exact areaR15RLRLLRL p w left
  · exact areaR15RLRLLRR p w right

theorem areaR15RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRLL 7 hit with left | right
  · exact areaR15RLRLLL p w left
  · exact areaR15RLRLLR p w right

def boxR15RLRLR : Box := [(10611356628042660,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(1872926028265405,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12146578210763612),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRLR : EfficientHigh.check ruleR15RLRLR boxR15RLRLR = true := by decide +kernel

theorem areaR15RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLR boxR15RLRLR).symm.trans geometryR15RLRLR) hit

theorem areaR15RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRL 0 hit with left | right
  · exact areaR15RLRLL p w left
  · exact areaR15RLRLR p w right

def boxR15RLRR : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(1872926028265405,8610882487532388),(-16318180760227671,-10878787173485114),(12146578210763612,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7]⟩,(.cut 3 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRR : EfficientHigh.check ruleR15RLRR boxR15RLRR = true := by decide +kernel

theorem areaR15RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRR boxR15RLRR).symm.trans geometryR15RLRR) hit

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLR 6 hit with left | right
  · exact areaR15RLRL p w left
  · exact areaR15RLRR p w right

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(1872926028265405,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 0 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (270,17854,8,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0270B016
