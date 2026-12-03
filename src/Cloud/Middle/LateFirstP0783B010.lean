import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0783B010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(1024821116805920,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,16260673035577881),(-5439393586742557,0),(0,4305441243766194)]

def boxR00L : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(1024821116805920,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,16260673035577881),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(1024821116805920,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,16260673035577881),(-5439393586742557,0),(0,4305441243766194)]

def boxR00RL : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(1024821116805920,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,16260673035577881),(-5439393586742557,0),(0,4305441243766194)]

def boxR00RLL : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(10611356628042660,12379916066049770),(-10878787173485114,-5439393586742557),(1024821116805920,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,16260673035577881),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit

def boxR00RLR : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(1024821116805920,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,16260673035577881),(-5439393586742557,0),(0,4305441243766194)]

def boxR00RLRL : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(1024821116805920,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12435777761555134),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 9, 2, 1, 11, 4, 8]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRL : EfficientHigh.check ruleR00RLRL boxR00RLRL = true := by decide +kernel

theorem areaR00RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRL boxR00RLRL).symm.trans geometryR00RLRL) hit

def boxR00RLRR : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(1024821116805920,8610882487532388),(-21757574346970227,-16318180760227671),(12435777761555134,16260673035577881),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 9, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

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

def boxR00RR : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(1024821116805920,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,16260673035577881),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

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

theorem source_R00 : stationaryView.lookup (783,7177,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,14148475504056880),(-5439393586742557,0),(301773600951140,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16967991099230122),(-5439393586742557,0),(0,4305441243766194)]

def boxR01L : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,10611356628042660),(-5439393586742557,0),(301773600951140,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16967991099230122),(-5439393586742557,0),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-5439393586742557,0),(301773600951140,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16967991099230122),(-5439393586742557,0),(0,4305441243766194)]

def boxR01RL : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-5439393586742557,0),(301773600951140,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16967991099230122),(-5439393586742557,0),(0,4305441243766194)]

def boxR01RLL : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(10611356628042660,12379916066049770),(-5439393586742557,0),(301773600951140,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16967991099230122),(-5439393586742557,0),(0,4305441243766194)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit

def boxR01RLR : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(12379916066049770,14148475504056880),(-5439393586742557,0),(301773600951140,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16967991099230122),(-5439393586742557,0),(0,4305441243766194)]

def boxR01RLRL : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(12379916066049770,14148475504056880),(-5439393586742557,0),(301773600951140,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12789436793381255),(-5439393586742557,0),(0,4305441243766194)]

def ruleR01RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RLRL : EfficientHigh.check ruleR01RLRL boxR01RLRL = true := by decide +kernel

theorem areaR01RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRL boxR01RLRL).symm.trans geometryR01RLRL) hit

def boxR01RLRR : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(12379916066049770,14148475504056880),(-5439393586742557,0),(301773600951140,8610882487532388),(-16318180760227671,-10878787173485114),(12789436793381255,16967991099230122),(-5439393586742557,0),(0,4305441243766194)]

def ruleR01RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RLRR : EfficientHigh.check ruleR01RLRR boxR01RLRR = true := by decide +kernel

theorem areaR01RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRR boxR01RLRR).symm.trans geometryR01RLRR) hit

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLR 6 hit with left | right
  · exact areaR01RLRL p w left
  · exact areaR01RLRR p w right

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-5439393586742557,0),(301773600951140,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16967991099230122),(-5439393586742557,0),(0,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (783,7177,6,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR02RL : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR02RLL : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(10611356628042660,12379916066049770),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit

def boxR02RLR : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR02RLRL : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR02RLRLL : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,2152720621883097)]

def boxR02RLRLLL : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,1076360310941548)]

def boxR02RLRLLLL : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-8159090380113836),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,1076360310941548)]

def boxR02RLRLLLLL : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,1076360310941548)]

def ruleR02RLRLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLLLLL : EfficientHigh.check ruleR02RLRLLLLL boxR02RLRLLLLL = true := by decide +kernel

theorem areaR02RLRLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLLLL boxR02RLRLLLLL).symm.trans geometryR02RLRLLLLL) hit

def boxR02RLRLLLLR : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,1076360310941548)]

def ruleR02RLRLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLLLLR : EfficientHigh.check ruleR02RLRLLLLR boxR02RLRLLLLR = true := by decide +kernel

theorem areaR02RLRLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLLLR boxR02RLRLLLLR).symm.trans geometryR02RLRLLLLR) hit

theorem areaR02RLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLLLL 4 hit with left | right
  · exact areaR02RLRLLLLL p w left
  · exact areaR02RLRLLLLR p w right

def boxR02RLRLLLR : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-8159090380113836,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,1076360310941548)]

def ruleR02RLRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR02RLRLLLR : EfficientHigh.check ruleR02RLRLLLR boxR02RLRLLLR = true := by decide +kernel

theorem areaR02RLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLLR boxR02RLRLLLR).symm.trans geometryR02RLRLLLR) hit

theorem areaR02RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLLL 3 hit with left | right
  · exact areaR02RLRLLLL p w left
  · exact areaR02RLRLLLR p w right

def boxR02RLRLLR : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def boxR02RLRLLRL : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(1076360310941548,1614540466412322)]

def boxR02RLRLLRLL : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(1076360310941548,1614540466412322)]

def ruleR02RLRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLLRLL : EfficientHigh.check ruleR02RLRLLRLL boxR02RLRLLRLL = true := by decide +kernel

theorem areaR02RLRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLRLL boxR02RLRLLRLL).symm.trans geometryR02RLRLLRLL) hit

def boxR02RLRLLRLR : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(1076360310941548,1614540466412322)]

def ruleR02RLRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLLRLR : EfficientHigh.check ruleR02RLRLLRLR boxR02RLRLLRLR = true := by decide +kernel

theorem areaR02RLRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLRLR boxR02RLRLLRLR).symm.trans geometryR02RLRLLRLR) hit

theorem areaR02RLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLLRL 4 hit with left | right
  · exact areaR02RLRLLRLL p w left
  · exact areaR02RLRLLRLR p w right

def boxR02RLRLLRR : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(1614540466412322,2152720621883097)]

def boxR02RLRLLRRL : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(1614540466412322,2152720621883097)]

def ruleR02RLRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLLRRL : EfficientHigh.check ruleR02RLRLLRRL boxR02RLRLLRRL = true := by decide +kernel

theorem areaR02RLRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLRRL boxR02RLRLLRRL).symm.trans geometryR02RLRLLRRL) hit

def boxR02RLRLLRRR : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(1614540466412322,2152720621883097)]

def ruleR02RLRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLLRRR : EfficientHigh.check ruleR02RLRLLRRR boxR02RLRLLRRR = true := by decide +kernel

theorem areaR02RLRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLRRR boxR02RLRLLRRR).symm.trans geometryR02RLRLLRRR) hit

theorem areaR02RLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLLRR 4 hit with left | right
  · exact areaR02RLRLLRRL p w left
  · exact areaR02RLRLLRRR p w right

theorem areaR02RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLLR 8 hit with left | right
  · exact areaR02RLRLLRL p w left
  · exact areaR02RLRLLRR p w right

theorem areaR02RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLL 8 hit with left | right
  · exact areaR02RLRLLL p w left
  · exact areaR02RLRLLR p w right

def boxR02RLRLR : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR02RLRLRL : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def boxR02RLRLRLL : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-8159090380113836),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def boxR02RLRLRLLL : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def ruleR02RLRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLRLLL : EfficientHigh.check ruleR02RLRLRLLL boxR02RLRLRLLL = true := by decide +kernel

theorem areaR02RLRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLRLLL boxR02RLRLRLLL).symm.trans geometryR02RLRLRLLL) hit

def boxR02RLRLRLLR : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def ruleR02RLRLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLRLLR : EfficientHigh.check ruleR02RLRLRLLR boxR02RLRLRLLR = true := by decide +kernel

theorem areaR02RLRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLRLLR boxR02RLRLRLLR).symm.trans geometryR02RLRLRLLR) hit

theorem areaR02RLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLRLL 4 hit with left | right
  · exact areaR02RLRLRLLL p w left
  · exact areaR02RLRLRLLR p w right

def boxR02RLRLRLR : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-8159090380113836,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def ruleR02RLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7, 4, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLRLR : EfficientHigh.check ruleR02RLRLRLR boxR02RLRLRLR = true := by decide +kernel

theorem areaR02RLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLRLR boxR02RLRLRLR).symm.trans geometryR02RLRLRLR) hit

theorem areaR02RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLRL 3 hit with left | right
  · exact areaR02RLRLRLL p w left
  · exact areaR02RLRLRLR p w right

def boxR02RLRLRR : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def boxR02RLRLRRL : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,3767261088295419)]

def boxR02RLRLRRLL : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,3767261088295419)]

def ruleR02RLRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLRRLL : EfficientHigh.check ruleR02RLRLRRLL boxR02RLRLRRLL = true := by decide +kernel

theorem areaR02RLRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLRRLL boxR02RLRLRRLL).symm.trans geometryR02RLRLRRLL) hit

def boxR02RLRLRRLR : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,3767261088295419)]

def ruleR02RLRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLRRLR : EfficientHigh.check ruleR02RLRLRRLR boxR02RLRLRRLR = true := by decide +kernel

theorem areaR02RLRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLRRLR boxR02RLRLRRLR).symm.trans geometryR02RLRLRRLR) hit

theorem areaR02RLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLRRL 4 hit with left | right
  · exact areaR02RLRLRRLL p w left
  · exact areaR02RLRLRRLR p w right

def boxR02RLRLRRR : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(3767261088295419,4305441243766194)]

def boxR02RLRLRRRL : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(3767261088295419,4305441243766194)]

def ruleR02RLRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR02RLRLRRRL : EfficientHigh.check ruleR02RLRLRRRL boxR02RLRLRRRL = true := by decide +kernel

theorem areaR02RLRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLRRRL boxR02RLRLRRRL).symm.trans geometryR02RLRLRRRL) hit

def boxR02RLRLRRRR : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(3767261088295419,4305441243766194)]

def ruleR02RLRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLRRRR : EfficientHigh.check ruleR02RLRLRRRR boxR02RLRLRRRR = true := by decide +kernel

theorem areaR02RLRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLRRRR boxR02RLRLRRRR).symm.trans geometryR02RLRLRRRR) hit

theorem areaR02RLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLRRR 4 hit with left | right
  · exact areaR02RLRLRRRL p w left
  · exact areaR02RLRLRRRR p w right

theorem areaR02RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLRR 8 hit with left | right
  · exact areaR02RLRLRRL p w left
  · exact areaR02RLRLRRR p w right

theorem areaR02RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLR 8 hit with left | right
  · exact areaR02RLRLRL p w left
  · exact areaR02RLRLRR p w right

theorem areaR02RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRL 8 hit with left | right
  · exact areaR02RLRLL p w left
  · exact areaR02RLRLR p w right

def boxR02RLRR : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRR : EfficientHigh.check ruleR02RLRR boxR02RLRR = true := by decide +kernel

theorem areaR02RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRR boxR02RLRR).symm.trans geometryR02RLRR) hit

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLR 6 hit with left | right
  · exact areaR02RLRL p w left
  · exact areaR02RLRR p w right

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 0 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (783,7177,8,0) = some boxR02 := by native_decide

def boxR03 : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,15440125830382261),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(8610882487532388,15440125830382261),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,15440125830382261),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR03RL : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,15440125830382261),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR03RLL : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(10611356628042660,12379916066049770),(-10878787173485114,-5439393586742557),(8610882487532388,15440125830382261),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit

def boxR03RLR : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,15440125830382261),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR03RLRL : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,15440125830382261),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 9, 6, 1, 11, 4, 8]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR03RLRL : EfficientHigh.check ruleR03RLRL boxR03RLRL = true := by decide +kernel

theorem areaR03RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRL boxR03RLRL).symm.trans geometryR03RLRL) hit

def boxR03RLRR : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,15440125830382261),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR03RLRR : EfficientHigh.check ruleR03RLRR boxR03RLRR = true := by decide +kernel

theorem areaR03RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRR boxR03RLRR).symm.trans geometryR03RLRR) hit

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLR 6 hit with left | right
  · exact areaR03RLRL p w left
  · exact areaR03RLRR p w right

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,15440125830382261),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 0 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (783,7177,9,0) = some boxR03 := by native_decide

def boxR04 : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR04RL : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR04RLL : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(10611356628042660,12379916066049770),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit

def boxR04RLR : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,1) .done .done) .done)

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 0 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (783,7177,10,0) = some boxR04 := by native_decide

def boxR05 : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,14148475504056880),(-5439393586742557,0),(8610882487532388,16397376379530995),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,10611356628042660),(-5439393586742557,0),(8610882487532388,16397376379530995),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-5439393586742557,0),(8610882487532388,16397376379530995),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RL : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-5439393586742557,0),(8610882487532388,16397376379530995),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RLL : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(10611356628042660,12379916066049770),(-5439393586742557,0),(8610882487532388,16397376379530995),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit

def boxR05RLR : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(12379916066049770,14148475504056880),(-5439393586742557,0),(8610882487532388,16397376379530995),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,1) .done .done) .done)

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-5439393586742557,0),(8610882487532388,16397376379530995),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 0 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (783,7177,12,0) = some boxR05 := by native_decide

def boxR06 : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,13758177646475278),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (783,7177,13,0) = some boxR06 := by native_decide

def boxR07 : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(7074237752028440,14148475504056880),(-5439393586742557,0),(8610882487532388,14643615597405813),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (783,7177,16,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR08L : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR08RL : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR08RLL : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(10611356628042660,12379916066049770),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit

def boxR08RLR : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR08RLRL : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR08RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRL : EfficientHigh.check ruleR08RLRL boxR08RLRL = true := by decide +kernel

theorem areaR08RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRL boxR08RLRL).symm.trans geometryR08RLRL) hit

def boxR08RLRR : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR08RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR08RLRR : EfficientHigh.check ruleR08RLRR boxR08RLRR = true := by decide +kernel

theorem areaR08RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRR boxR08RLRR).symm.trans geometryR08RLRR) hit

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLR 4 hit with left | right
  · exact areaR08RLRL p w left
  · exact areaR08RLRR p w right

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 0 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (783,7177,17,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR09L : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,0) .done .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (783,7177,18,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,10611356628042660),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 4, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (783,7177,19,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR11L : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,10611356628042660),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR11RL : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR11RLL : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(10611356628042660,12379916066049770),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit

def boxR11RLR : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(12379916066049770,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR11RLRL : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(12379916066049770,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RLRL : EfficientHigh.check ruleR11RLRL boxR11RLRL = true := by decide +kernel

theorem areaR11RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRL boxR11RLRL).symm.trans geometryR11RLRL) hit

def boxR11RLRR : Box := [(14148475504056880,16506554754733027),(424454265121706416,438602740625763297),(12379916066049770,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR11RLRR : EfficientHigh.check ruleR11RLRR boxR11RLRR = true := by decide +kernel

theorem areaR11RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRR boxR11RLRR).symm.trans geometryR11RLRR) hit

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLR 4 hit with left | right
  · exact areaR11RLRL p w left
  · exact areaR11RLRR p w right

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 0 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (783,7177,20,0) = some boxR11 := by native_decide

def boxR12 : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 4, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (783,7177,21,0) = some boxR12 := by native_decide

def boxR13 : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR13RL : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR13RLL : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(10611356628042660,12379916066049770),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit

def boxR13RLR : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR13RLRL : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRL : EfficientHigh.check ruleR13RLRL boxR13RLRL = true := by decide +kernel

theorem areaR13RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRL boxR13RLRL).symm.trans geometryR13RLRL) hit

def boxR13RLRR : Box := [(14148475504056880,16506554754733027),(438602740625763297,452751216129820178),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (0,1) .done .done) .done))

theorem geometryR13RLRR : EfficientHigh.check ruleR13RLRR boxR13RLRR = true := by decide +kernel

theorem areaR13RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRR boxR13RLRR).symm.trans geometryR13RLRR) hit

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLR 4 hit with left | right
  · exact areaR13RLRL p w left
  · exact areaR13RLRR p w right

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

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

theorem source_R13 : stationaryView.lookup (783,7177,22,0) = some boxR13 := by native_decide

def boxR14 : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(7074237752028440,10611356628042660),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(10611356628042660,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 4, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (783,7177,23,0) = some boxR14 := by native_decide

def boxR15 : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR15L : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(7074237752028440,10611356628042660),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(10611356628042660,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 4, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (783,7177,24,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0783B010
