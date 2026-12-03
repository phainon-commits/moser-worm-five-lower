import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0783B006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00RL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00RLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(3537118876014220,5305678314021330),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit

def boxR00RLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00RLRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 4, 8, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,0) .done (.branch (0,0) (.branch (2,1) .done .done) .done)) .done))

theorem geometryR00RLRL : EfficientHigh.check ruleR00RLRL boxR00RLRL = true := by decide +kernel

theorem areaR00RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRL boxR00RLRL).symm.trans geometryR00RLRL) hit

def boxR00RLRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 7, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(11790396253380733,14148475504056880),(438602740625763297,452751216129820178),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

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

theorem source_R00 : stationaryView.lookup (783,3067,29,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,12910706841843327),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,12910706841843327),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,12910706841843327),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01RL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,12910706841843327),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01RLL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(3537118876014220,5305678314021330),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,12910706841843327),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit

def boxR01RLR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,12910706841843327),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 8, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) (.branch (2,0) .done (.branch (2,1) .done .done)) .done)))

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(11790396253380733,14148475504056880),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,12910706841843327),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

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

theorem source_R01 : stationaryView.lookup (783,3067,30,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,12910706841843327),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02L : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,12910706841843327),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,12910706841843327),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,12910706841843327),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RLL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(3537118876014220,5305678314021330),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,12910706841843327),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit

def boxR02RLR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,12910706841843327),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RLRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12910706841843327),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RLRLL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12910706841843327),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR02RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLL : EfficientHigh.check ruleR02RLRLL boxR02RLRLL = true := by decide +kernel

theorem areaR02RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLL boxR02RLRLL).symm.trans geometryR02RLRLL) hit

def boxR02RLRLR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12910706841843327),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR02RLRLRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12910706841843327),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR02RLRLRLL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12910706841843327),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR02RLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLRLL : EfficientHigh.check ruleR02RLRLRLL boxR02RLRLRLL = true := by decide +kernel

theorem areaR02RLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLRLL boxR02RLRLRLL).symm.trans geometryR02RLRLRLL) hit

def boxR02RLRLRLR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12910706841843327),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR02RLRLRLRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12910706841843327),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR02RLRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR02RLRLRLRL : EfficientHigh.check ruleR02RLRLRLRL boxR02RLRLRLRL = true := by decide +kernel

theorem areaR02RLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLRLRL boxR02RLRLRLRL).symm.trans geometryR02RLRLRLRL) hit

def boxR02RLRLRLRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12910706841843327),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR02RLRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 8, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLRLRR : EfficientHigh.check ruleR02RLRLRLRR boxR02RLRLRLRR = true := by decide +kernel

theorem areaR02RLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLRLRR boxR02RLRLRLRR).symm.trans geometryR02RLRLRLRR) hit

theorem areaR02RLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLRLR 4 hit with left | right
  · exact areaR02RLRLRLRL p w left
  · exact areaR02RLRLRLRR p w right

theorem areaR02RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLRL 7 hit with left | right
  · exact areaR02RLRLRLL p w left
  · exact areaR02RLRLRLR p w right

def boxR02RLRLRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12910706841843327),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02RLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLRR : EfficientHigh.check ruleR02RLRLRR boxR02RLRLRR = true := by decide +kernel

theorem areaR02RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLRR boxR02RLRLRR).symm.trans geometryR02RLRLRR) hit

theorem areaR02RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLR 8 hit with left | right
  · exact areaR02RLRLRL p w left
  · exact areaR02RLRLRR p w right

theorem areaR02RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRL 7 hit with left | right
  · exact areaR02RLRLL p w left
  · exact areaR02RLRLR p w right

def boxR02RLRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12910706841843327),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RLRRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12910706841843327),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR02RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRL : EfficientHigh.check ruleR02RLRRL boxR02RLRRL = true := by decide +kernel

theorem areaR02RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRL boxR02RLRRL).symm.trans geometryR02RLRRL) hit

def boxR02RLRRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12910706841843327),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR02RLRRRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12910706841843327),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR02RLRRRLL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12910706841843327),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR02RLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRRLL : EfficientHigh.check ruleR02RLRRRLL boxR02RLRRRLL = true := by decide +kernel

theorem areaR02RLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRRLL boxR02RLRRRLL).symm.trans geometryR02RLRRRLL) hit

def boxR02RLRRRLR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12910706841843327),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR02RLRRRLRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,12910706841843327),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR02RLRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 7, 8, 12]⟩,.terminal⟩] .done

theorem geometryR02RLRRRLRL : EfficientHigh.check ruleR02RLRRRLRL boxR02RLRRRLRL = true := by decide +kernel

theorem areaR02RLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRRLRL boxR02RLRRRLRL).symm.trans geometryR02RLRRRLRL) hit

def boxR02RLRRRLRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12910706841843327),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR02RLRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR02RLRRRLRR : EfficientHigh.check ruleR02RLRRRLRR boxR02RLRRRLRR = true := by decide +kernel

theorem areaR02RLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRRLRR boxR02RLRRRLRR).symm.trans geometryR02RLRRRLRR) hit

theorem areaR02RLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRRRLR 4 hit with left | right
  · exact areaR02RLRRRLRL p w left
  · exact areaR02RLRRRLRR p w right

theorem areaR02RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRRRL 7 hit with left | right
  · exact areaR02RLRRRLL p w left
  · exact areaR02RLRRRLR p w right

def boxR02RLRRRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12910706841843327),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02RLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRRR : EfficientHigh.check ruleR02RLRRRR boxR02RLRRRR = true := by decide +kernel

theorem areaR02RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRRR boxR02RLRRRR).symm.trans geometryR02RLRRRR) hit

theorem areaR02RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRRR 8 hit with left | right
  · exact areaR02RLRRRL p w left
  · exact areaR02RLRRRR p w right

theorem areaR02RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRR 7 hit with left | right
  · exact areaR02RLRRL p w left
  · exact areaR02RLRRR p w right

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLR 5 hit with left | right
  · exact areaR02RLRL p w left
  · exact areaR02RLRR p w right

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(11790396253380733,14148475504056880),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,12910706841843327),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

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

theorem source_R02 : stationaryView.lookup (783,3067,31,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,14701155747972920),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03L : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,14701155747972920),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,14701155747972920),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03RL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,14701155747972920),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03RLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(3537118876014220,5305678314021330),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,14701155747972920),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit

def boxR03RLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,14701155747972920),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03RLRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14701155747972920),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03RLRLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14701155747972920),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR03RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03RLRLL : EfficientHigh.check ruleR03RLRLL boxR03RLRLL = true := by decide +kernel

theorem areaR03RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRLL boxR03RLRLL).symm.trans geometryR03RLRLL) hit

def boxR03RLRLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14701155747972920),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR03RLRLRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14701155747972920),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR03RLRLRLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14701155747972920),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR03RLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03RLRLRLL : EfficientHigh.check ruleR03RLRLRLL boxR03RLRLRLL = true := by decide +kernel

theorem areaR03RLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRLRLL boxR03RLRLRLL).symm.trans geometryR03RLRLRLL) hit

def boxR03RLRLRLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14701155747972920),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR03RLRLRLRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,14701155747972920),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR03RLRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 7, 8, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03RLRLRLRL : EfficientHigh.check ruleR03RLRLRLRL boxR03RLRLRLRL = true := by decide +kernel

theorem areaR03RLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRLRLRL boxR03RLRLRLRL).symm.trans geometryR03RLRLRLRL) hit

def boxR03RLRLRLRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14701155747972920),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR03RLRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 7, 4, 8, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR03RLRLRLRR : EfficientHigh.check ruleR03RLRLRLRR boxR03RLRLRLRR = true := by decide +kernel

theorem areaR03RLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRLRLRR boxR03RLRLRLRR).symm.trans geometryR03RLRLRLRR) hit

theorem areaR03RLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLRLRLR 4 hit with left | right
  · exact areaR03RLRLRLRL p w left
  · exact areaR03RLRLRLRR p w right

theorem areaR03RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLRLRL 7 hit with left | right
  · exact areaR03RLRLRLL p w left
  · exact areaR03RLRLRLR p w right

def boxR03RLRLRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14701155747972920),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR03RLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03RLRLRR : EfficientHigh.check ruleR03RLRLRR boxR03RLRLRR = true := by decide +kernel

theorem areaR03RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRLRR boxR03RLRLRR).symm.trans geometryR03RLRLRR) hit

theorem areaR03RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLRLR 8 hit with left | right
  · exact areaR03RLRLRL p w left
  · exact areaR03RLRLRR p w right

theorem areaR03RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLRL 7 hit with left | right
  · exact areaR03RLRLL p w left
  · exact areaR03RLRLR p w right

def boxR03RLRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,14701155747972920),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03RLRRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,14701155747972920),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR03RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03RLRRL : EfficientHigh.check ruleR03RLRRL boxR03RLRRL = true := by decide +kernel

theorem areaR03RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRRL boxR03RLRRL).symm.trans geometryR03RLRRL) hit

def boxR03RLRRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,14701155747972920),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR03RLRRRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,14701155747972920),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR03RLRRRL : FullHigh.Rule := .corner [⟨⟨5166069147272960,[9, 2, 10, 1, 7, 8, 12]⟩,.terminal⟩,⟨⟨66891524890654976,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR03RLRRRL : EfficientHigh.check ruleR03RLRRRL boxR03RLRRRL = true := by decide +kernel

theorem areaR03RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRRRL boxR03RLRRRL).symm.trans geometryR03RLRRRL) hit

def boxR03RLRRRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,14701155747972920),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR03RLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03RLRRRR : EfficientHigh.check ruleR03RLRRRR boxR03RLRRRR = true := by decide +kernel

theorem areaR03RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRRRR boxR03RLRRRR).symm.trans geometryR03RLRRRR) hit

theorem areaR03RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLRRR 8 hit with left | right
  · exact areaR03RLRRRL p w left
  · exact areaR03RLRRRR p w right

theorem areaR03RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLRR 7 hit with left | right
  · exact areaR03RLRRL p w left
  · exact areaR03RLRRR p w right

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLR 5 hit with left | right
  · exact areaR03RLRL p w left
  · exact areaR03RLRR p w right

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(11790396253380733,14148475504056880),(438602740625763297,452751216129820178),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,14701155747972920),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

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

theorem source_R03 : stationaryView.lookup (783,3067,33,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-10878787173485114,0),(8610882487532388,16798644224025945),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04L : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-10878787173485114,0),(8610882487532388,16798644224025945),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-10878787173485114,0),(8610882487532388,16798644224025945),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-10878787173485114,0),(8610882487532388,16798644224025945),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RLL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(3537118876014220,5305678314021330),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-10878787173485114,0),(8610882487532388,16798644224025945),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit

def boxR04RLR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-10878787173485114,0),(8610882487532388,16798644224025945),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RLRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-10878787173485114,-5439393586742557),(8610882487532388,16798644224025945),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RLRL : FullHigh.Rule := .corner [⟨⟨67066065721840896,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨4187223871025664,[8, 12, 9, 6, 10, 1]⟩,.terminal⟩,⟨⟨804304445061376,[4, 12, 9, 6, 10, 1]⟩,.terminal⟩] .done

theorem geometryR04RLRL : EfficientHigh.check ruleR04RLRL boxR04RLRL = true := by decide +kernel

theorem areaR04RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRL boxR04RLRL).symm.trans geometryR04RLRL) hit

def boxR04RLRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-5439393586742557,0),(8610882487532388,16798644224025945),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 7, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,0) .done (.branch (0,1) (.branch (2,0) .done (.branch (1,1) .done (.branch (2,1) .done .done))) .done)) .done)

theorem geometryR04RLRR : EfficientHigh.check ruleR04RLRR boxR04RLRR = true := by decide +kernel

theorem areaR04RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRR boxR04RLRR).symm.trans geometryR04RLRR) hit

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLR 5 hit with left | right
  · exact areaR04RLRL p w left
  · exact areaR04RLRR p w right

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(11790396253380733,14148475504056880),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-10878787173485114,0),(8610882487532388,16798644224025945),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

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

theorem source_R04 : stationaryView.lookup (783,3067,34,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,0),(8610882487532388,16798644224025945),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,0),(8610882487532388,16798644224025945),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,0),(8610882487532388,16798644224025945),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05RL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,0),(8610882487532388,16798644224025945),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05RLL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(3537118876014220,5305678314021330),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,0),(8610882487532388,16798644224025945),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit

def boxR05RLR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,0),(8610882487532388,16798644224025945),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05RLRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,-5439393586742557),(8610882487532388,16798644224025945),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05RLRLL : Box := [(9432317002704587,10611356628042660),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,-5439393586742557),(8610882487532388,16798644224025945),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05RLRLLL : Box := [(9432317002704587,10611356628042660),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,-5439393586742557),(8610882487532388,16798644224025945),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR05RLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RLRLLL : EfficientHigh.check ruleR05RLRLLL boxR05RLRLLL = true := by decide +kernel

theorem areaR05RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRLLL boxR05RLRLLL).symm.trans geometryR05RLRLLL) hit

def boxR05RLRLLR : Box := [(9432317002704587,10611356628042660),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,-5439393586742557),(8610882487532388,16798644224025945),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR05RLRLLRL : Box := [(9432317002704587,10611356628042660),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,-5439393586742557),(8610882487532388,16798644224025945),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR05RLRLLRL : FullHigh.Rule := .corner [⟨⟨61032176667498240,[8, 12, 9, 6, 10, 1]⟩,.terminal⟩,⟨⟨11025417370429696,[4, 12, 9, 6, 10, 1]⟩,.terminal⟩] .done

theorem geometryR05RLRLLRL : EfficientHigh.check ruleR05RLRLLRL boxR05RLRLLRL = true := by decide +kernel

theorem areaR05RLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRLLRL boxR05RLRLLRL).symm.trans geometryR05RLRLLRL) hit

def boxR05RLRLLRR : Box := [(9432317002704587,10611356628042660),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,-5439393586742557),(8610882487532388,16798644224025945),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR05RLRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RLRLLRR : EfficientHigh.check ruleR05RLRLLRR boxR05RLRLLRR = true := by decide +kernel

theorem areaR05RLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRLLRR boxR05RLRLLRR).symm.trans geometryR05RLRLLRR) hit

theorem areaR05RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLRLLR 8 hit with left | right
  · exact areaR05RLRLLRL p w left
  · exact areaR05RLRLLRR p w right

theorem areaR05RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLRLL 7 hit with left | right
  · exact areaR05RLRLLL p w left
  · exact areaR05RLRLLR p w right

def boxR05RLRLR : Box := [(10611356628042660,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,-5439393586742557),(8610882487532388,16798644224025945),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RLRLR : EfficientHigh.check ruleR05RLRLR boxR05RLRLR = true := by decide +kernel

theorem areaR05RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRLR boxR05RLRLR).symm.trans geometryR05RLRLR) hit

theorem areaR05RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLRL 0 hit with left | right
  · exact areaR05RLRLL p w left
  · exact areaR05RLRLR p w right

def boxR05RLRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-5439393586742557,0),(8610882487532388,16798644224025945),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 7, 4, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RLRR : EfficientHigh.check ruleR05RLRR boxR05RLRR = true := by decide +kernel

theorem areaR05RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRR boxR05RLRR).symm.trans geometryR05RLRR) hit

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLR 5 hit with left | right
  · exact areaR05RLRL p w left
  · exact areaR05RLRR p w right

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(11790396253380733,14148475504056880),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,0),(8610882487532388,16798644224025945),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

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

theorem source_R05 : stationaryView.lookup (783,3067,35,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(3537118876014220,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06RL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(3537118876014220,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06RLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(3537118876014220,5305678314021330),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit

def boxR06RLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06RLRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06RLRLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR06RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRLL : EfficientHigh.check ruleR06RLRLL boxR06RLRLL = true := by decide +kernel

theorem areaR06RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLL boxR06RLRLL).symm.trans geometryR06RLRLL) hit

def boxR06RLRLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR06RLRLRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR06RLRLRLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR06RLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRLRLL : EfficientHigh.check ruleR06RLRLRLL boxR06RLRLRLL = true := by decide +kernel

theorem areaR06RLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLRLL boxR06RLRLRLL).symm.trans geometryR06RLRLRLL) hit

def boxR06RLRLRLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR06RLRLRLRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR06RLRLRLRLL : Box := [(9432317002704587,10611356628042660),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR06RLRLRLRLLL : Box := [(9432317002704587,10611356628042660),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR06RLRLRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 10, 1, 4, 8, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRLRLRLLL : EfficientHigh.check ruleR06RLRLRLRLLL boxR06RLRLRLRLLL = true := by decide +kernel

theorem areaR06RLRLRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLRLRLLL boxR06RLRLRLRLLL).symm.trans geometryR06RLRLRLRLLL) hit

def boxR06RLRLRLRLLR : Box := [(9432317002704587,10611356628042660),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR06RLRLRLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRLRLRLLR : EfficientHigh.check ruleR06RLRLRLRLLR boxR06RLRLRLRLLR = true := by decide +kernel

theorem areaR06RLRLRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLRLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLRLRLLR boxR06RLRLRLRLLR).symm.trans geometryR06RLRLRLRLLR) hit

theorem areaR06RLRLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRLRLRLL 8 hit with left | right
  · exact areaR06RLRLRLRLLL p w left
  · exact areaR06RLRLRLRLLR p w right

def boxR06RLRLRLRLR : Box := [(10611356628042660,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR06RLRLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRLRLRLR : EfficientHigh.check ruleR06RLRLRLRLR boxR06RLRLRLRLR = true := by decide +kernel

theorem areaR06RLRLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLRLRLR boxR06RLRLRLRLR).symm.trans geometryR06RLRLRLRLR) hit

theorem areaR06RLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRLRLRL 0 hit with left | right
  · exact areaR06RLRLRLRLL p w left
  · exact areaR06RLRLRLRLR p w right

def boxR06RLRLRLRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR06RLRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 7, 4, 8, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRLRLRR : EfficientHigh.check ruleR06RLRLRLRR boxR06RLRLRLRR = true := by decide +kernel

theorem areaR06RLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLRLRR boxR06RLRLRLRR).symm.trans geometryR06RLRLRLRR) hit

theorem areaR06RLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRLRLR 6 hit with left | right
  · exact areaR06RLRLRLRL p w left
  · exact areaR06RLRLRLRR p w right

theorem areaR06RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRLRL 7 hit with left | right
  · exact areaR06RLRLRLL p w left
  · exact areaR06RLRLRLR p w right

def boxR06RLRLRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRLRR : EfficientHigh.check ruleR06RLRLRR boxR06RLRLRR = true := by decide +kernel

theorem areaR06RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLRR boxR06RLRLRR).symm.trans geometryR06RLRLRR) hit

theorem areaR06RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRLR 8 hit with left | right
  · exact areaR06RLRLRL p w left
  · exact areaR06RLRLRR p w right

theorem areaR06RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRL 7 hit with left | right
  · exact areaR06RLRLL p w left
  · exact areaR06RLRLR p w right

def boxR06RLRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06RLRRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR06RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRRL : EfficientHigh.check ruleR06RLRRL boxR06RLRRL = true := by decide +kernel

theorem areaR06RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRRL boxR06RLRRL).symm.trans geometryR06RLRRL) hit

def boxR06RLRRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR06RLRRRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR06RLRRRLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR06RLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRRRLL : EfficientHigh.check ruleR06RLRRRLL boxR06RLRRRLL = true := by decide +kernel

theorem areaR06RLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRRRLL boxR06RLRRRLL).symm.trans geometryR06RLRRRLL) hit

def boxR06RLRRRLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR06RLRRRLRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-5439393586742557,0),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR06RLRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 10, 1, 7, 4, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRRRLRL : EfficientHigh.check ruleR06RLRRRLRL boxR06RLRRRLRL = true := by decide +kernel

theorem areaR06RLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRRRLRL boxR06RLRRRLRL).symm.trans geometryR06RLRRRLRL) hit

def boxR06RLRRRLRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-5439393586742557,0),(12916323731298582,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR06RLRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 7, 4, 8, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRRRLRR : EfficientHigh.check ruleR06RLRRRLRR boxR06RLRRRLRR = true := by decide +kernel

theorem areaR06RLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRRRLRR boxR06RLRRRLRR).symm.trans geometryR06RLRRRLRR) hit

theorem areaR06RLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRRRLR 6 hit with left | right
  · exact areaR06RLRRRLRL p w left
  · exact areaR06RLRRRLRR p w right

theorem areaR06RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRRRL 7 hit with left | right
  · exact areaR06RLRRRLL p w left
  · exact areaR06RLRRRLR p w right

def boxR06RLRRRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRRRR : EfficientHigh.check ruleR06RLRRRR boxR06RLRRRR = true := by decide +kernel

theorem areaR06RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRRRR boxR06RLRRRR).symm.trans geometryR06RLRRRR) hit

theorem areaR06RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRRR 8 hit with left | right
  · exact areaR06RLRRRL p w left
  · exact areaR06RLRRRR p w right

theorem areaR06RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRR 7 hit with left | right
  · exact areaR06RLRRL p w left
  · exact areaR06RLRRR p w right

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLR 5 hit with left | right
  · exact areaR06RLRL p w left
  · exact areaR06RLRR p w right

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(11790396253380733,14148475504056880),(438602740625763297,452751216129820178),(3537118876014220,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 0 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (783,3067,37,0) = some boxR06 := by native_decide

def boxR07 : Box := [(11790396253380733,14148475504056880),(438602740625763297,442139859501777517),(8842797190035550,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-19037877553598949,-17678029156913310),(10763603109415485,12477799228382263),(-7479166181771017,-6799241983428197),(0,1076360310941548)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 10, 1, 7, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) .done .done))) .done)

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (783,3284,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(11790396253380733,14148475504056880),(438602740625763297,442139859501777517),(8842797190035550,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-17678029156913310,-16318180760227671),(10763603109415485,12537715117824800),(-7479166181771017,-6799241983428197),(0,1076360310941548)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (783,3284,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(11790396253380733,12379916066049769),(442139859501777517,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(7916775463171061,8610882487532388),(-20397725950284588,-19037877553598949),(10763603109415485,12002347370249326),(-7139204082599607,-6799241983428197),(2152720621883097,2690900777353871)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 7, 4, 8]⟩,.terminal⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (783,3379,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9377073046665498),(-19037877553598949,-16318180760227671),(9417777660961582,10763603109415485),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (783,3601,6,0) = some boxR10 := by native_decide

def boxR11 : Box := [(11790396253380733,12969435878718806),(431528502873734856,435065621749749076),(9727076909039105,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(12916323731298582,14261214592757814),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (783,3686,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21574602101309418,-20397725950284588),(10279427958948317,10763603109415485),(-16318180760227671,-15276314419552077),(13150002185307940,13718002655495371),(-6799241983428197,-5439393586742557),(2152720621883097,3537578948451406)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (783,3744,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,11790396253380733),(438602740625763297,442139859501777517),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR13L : Box := [(9432317002704587,10611356628042660),(438602740625763297,442139859501777517),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR13LL : Box := [(9432317002704587,10611356628042660),(438602740625763297,442139859501777517),(7074237752028440,7958517471031995),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit

def boxR13LR : Box := [(9432317002704587,10611356628042660),(438602740625763297,442139859501777517),(7958517471031995,8842797190035550),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR13LRL : Box := [(9432317002704587,10021836815373623),(438602740625763297,442139859501777517),(7958517471031995,8842797190035550),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR13LRLL : Box := [(9432317002704587,10021836815373623),(438602740625763297,442139859501777517),(7958517471031995,8842797190035550),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-21757574346970227,-20397725950284588),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR13LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 11, 4, 8, 5]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LRLL : EfficientHigh.check ruleR13LRLL boxR13LRLL = true := by decide +kernel

theorem areaR13LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLL boxR13LRLL).symm.trans geometryR13LRLL) hit

def boxR13LRLR : Box := [(9432317002704587,10021836815373623),(438602740625763297,442139859501777517),(7958517471031995,8842797190035550),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-20397725950284588,-19037877553598949),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR13LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 11, 4, 8]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LRLR : EfficientHigh.check ruleR13LRLR boxR13LRLR = true := by decide +kernel

theorem areaR13LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLR boxR13LRLR).symm.trans geometryR13LRLR) hit

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRL 5 hit with left | right
  · exact areaR13LRLL p w left
  · exact areaR13LRLR p w right

def boxR13LRR : Box := [(10021836815373623,10611356628042660),(438602740625763297,442139859501777517),(7958517471031995,8842797190035550),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 0 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(10611356628042660,11790396253380733),(438602740625763297,442139859501777517),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (783,3752,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,10021836815373623),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(11839963420357033,12378143575827807),(-21757574346970227,-19037877553598949),(13608671109213503,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (783,3757,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(11839963420357033,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(9432317002704587,10611356628042660),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(11839963420357033,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR15LL : Box := [(9432317002704587,10611356628042660),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(11839963420357033,12378143575827807),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR15LLL : Box := [(9432317002704587,10021836815373623),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(11839963420357033,12378143575827807),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR15LLLL : Box := [(9432317002704587,10021836815373623),(438602740625763297,442139859501777517),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(11839963420357033,12378143575827807),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15LLLL : EfficientHigh.check ruleR15LLLL boxR15LLLL = true := by decide +kernel

theorem areaR15LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLL boxR15LLLL).symm.trans geometryR15LLLL) hit

def boxR15LLLR : Box := [(9432317002704587,10021836815373623),(442139859501777517,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(11839963420357033,12378143575827807),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 6, 1, 11, 7, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LLLR : EfficientHigh.check ruleR15LLLR boxR15LLLR = true := by decide +kernel

theorem areaR15LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLR boxR15LLLR).symm.trans geometryR15LLLR) hit

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLL 1 hit with left | right
  · exact areaR15LLLL p w left
  · exact areaR15LLLR p w right

def boxR15LLR : Box := [(10021836815373623,10611356628042660),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(11839963420357033,12378143575827807),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨57939632987800320,[4, 9, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14117961050127616,[9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 0 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(9432317002704587,10611356628042660),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(12378143575827807,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨57939632987800320,[4, 9, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14117961050127616,[9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(10611356628042660,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(11839963420357033,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨57939632987800320,[4, 9, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14117961050127616,[9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (783,3757,13,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0783B006
