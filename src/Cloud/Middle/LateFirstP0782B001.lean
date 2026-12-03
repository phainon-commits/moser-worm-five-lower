import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0782B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,3537118876014220),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00RL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00RLL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(3537118876014220,5305678314021330),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit

def boxR00RLR : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00RLRL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 3, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,0) (.branch (2,0) .done .done) .done))

theorem geometryR00RLRL : EfficientHigh.check ruleR00RLRL boxR00RLRL = true := by decide +kernel

theorem areaR00RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRL boxR00RLRL).symm.trans geometryR00RLRL) hit

def boxR00RLRR : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00RLRRL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR00RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRRL : EfficientHigh.check ruleR00RLRRL boxR00RLRRL = true := by decide +kernel

theorem areaR00RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRL boxR00RLRRL).symm.trans geometryR00RLRRL) hit

def boxR00RLRRR : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR00RLRRRL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR00RLRRRLL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR00RLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRRRLL : EfficientHigh.check ruleR00RLRRRLL boxR00RLRRRLL = true := by decide +kernel

theorem areaR00RLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRRLL boxR00RLRRRLL).symm.trans geometryR00RLRRRLL) hit

def boxR00RLRRRLR : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR00RLRRRLRL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR00RLRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 4, 5, 12]⟩,(.cut 0 2 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRRRLRL : EfficientHigh.check ruleR00RLRRRLRL boxR00RLRRRLRL = true := by decide +kernel

theorem areaR00RLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRRLRL boxR00RLRRRLRL).symm.trans geometryR00RLRRRLRL) hit

def boxR00RLRRRLRR : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR00RLRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 10, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRRRLRR : EfficientHigh.check ruleR00RLRRRLRR boxR00RLRRRLRR = true := by decide +kernel

theorem areaR00RLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRRLRR boxR00RLRRRLRR).symm.trans geometryR00RLRRRLRR) hit

theorem areaR00RLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRRRLR 6 hit with left | right
  · exact areaR00RLRRRLRL p w left
  · exact areaR00RLRRRLRR p w right

theorem areaR00RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRRRL 7 hit with left | right
  · exact areaR00RLRRRLL p w left
  · exact areaR00RLRRRLR p w right

def boxR00RLRRRR : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00RLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRRRR : EfficientHigh.check ruleR00RLRRRR boxR00RLRRRR = true := by decide +kernel

theorem areaR00RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRRR boxR00RLRRRR).symm.trans geometryR00RLRRRR) hit

theorem areaR00RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRRR 8 hit with left | right
  · exact areaR00RLRRRL p w left
  · exact areaR00RLRRRR p w right

theorem areaR00RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRR 7 hit with left | right
  · exact areaR00RLRRL p w left
  · exact areaR00RLRRR p w right

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLR 4 hit with left | right
  · exact areaR00RLRL p w left
  · exact areaR00RLRR p w right

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(11790396253380733,14148475504056880),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R00 : stationaryView.lookup (782,1246,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,7074237752028440),(-5439393586742557,0),(0,8064590808700765),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,3537118876014220),(-5439393586742557,0),(0,8064590808700765),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8064590808700765),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01RL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8064590808700765),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 3, 1, 4, 5]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(11790396253380733,14148475504056880),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8064590808700765),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R01 : stationaryView.lookup (782,1246,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02L : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,3537118876014220),(-5439393586742557,0),(0,8530632665628289),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RLL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(3537118876014220,5305678314021330),(-5439393586742557,0),(0,8530632665628289),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit

def boxR02RLR : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RLRL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RLRLL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR02RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLL : EfficientHigh.check ruleR02RLRLL boxR02RLRLL = true := by decide +kernel

theorem areaR02RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLL boxR02RLRLL).symm.trans geometryR02RLRLL) hit

def boxR02RLRLR : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR02RLRLRL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR02RLRLRLL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR02RLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLRLL : EfficientHigh.check ruleR02RLRLRLL boxR02RLRLRLL = true := by decide +kernel

theorem areaR02RLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLRLL boxR02RLRLRLL).symm.trans geometryR02RLRLRLL) hit

def boxR02RLRLRLR : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR02RLRLRLRL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,4265316332814144),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR02RLRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 3, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLRLRL : EfficientHigh.check ruleR02RLRLRLRL boxR02RLRLRLRL = true := by decide +kernel

theorem areaR02RLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLRLRL boxR02RLRLRLRL).symm.trans geometryR02RLRLRLRL) hit

def boxR02RLRLRLRR : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(4265316332814144,8530632665628289),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR02RLRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 4, 5, 12]⟩,(.cut 0 2 true (.side 6 true) .terminal .terminal)⟩] .done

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

def boxR02RLRLRR : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02RLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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

def boxR02RLRR : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RLRRL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR02RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRL : EfficientHigh.check ruleR02RLRRL boxR02RLRRL = true := by decide +kernel

theorem areaR02RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRL boxR02RLRRL).symm.trans geometryR02RLRRL) hit

def boxR02RLRRR : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR02RLRRRL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR02RLRRRLL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR02RLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRRLL : EfficientHigh.check ruleR02RLRRRLL boxR02RLRRRLL = true := by decide +kernel

theorem areaR02RLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRRLL boxR02RLRRRLL).symm.trans geometryR02RLRRRLL) hit

def boxR02RLRRRLR : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR02RLRRRLRL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,4265316332814144),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR02RLRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 4, 5]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,0) .done (.branch (1,1) (.branch (0,0) .done .done) .done)))

theorem geometryR02RLRRRLRL : EfficientHigh.check ruleR02RLRRRLRL boxR02RLRRRLRL = true := by decide +kernel

theorem areaR02RLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRRLRL boxR02RLRRRLRL).symm.trans geometryR02RLRRRLRL) hit

def boxR02RLRRRLRR : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(4265316332814144,8530632665628289),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR02RLRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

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

def boxR02RLRRRR : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02RLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02RLR 6 hit with left | right
  · exact areaR02RLRL p w left
  · exact areaR02RLRR p w right

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(11790396253380733,14148475504056880),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R02 : stationaryView.lookup (782,1246,6,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,7560821036686863),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03L : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,3537118876014220),(-10878787173485114,-5439393586742557),(0,7560821036686863),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,7560821036686863),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03RL : Box := [(9432317002704587,11790396253380733),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,7560821036686863),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03RLL : Box := [(9432317002704587,11790396253380733),(382008838609535774,396157314113592655),(3537118876014220,5305678314021330),(-10878787173485114,-5439393586742557),(0,7560821036686863),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit

def boxR03RLR : Box := [(9432317002704587,11790396253380733),(382008838609535774,396157314113592655),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,7560821036686863),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03RLRL : Box := [(9432317002704587,11790396253380733),(382008838609535774,396157314113592655),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,7560821036686863),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03RLRL : FullHigh.Rule := .corner [⟨⟨13048712440210432,[9, 6, 1, 4, 5]⟩,.terminal⟩,⟨⟨59008881597717504,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03RLRL : EfficientHigh.check ruleR03RLRL boxR03RLRL = true := by decide +kernel

theorem areaR03RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRL boxR03RLRL).symm.trans geometryR03RLRL) hit

def boxR03RLRR : Box := [(9432317002704587,11790396253380733),(382008838609535774,396157314113592655),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,7560821036686863),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 8, 5]⟩,.terminal⟩] .done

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

def boxR03RR : Box := [(11790396253380733,14148475504056880),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,7560821036686863),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R03 : stationaryView.lookup (782,1246,7,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,7430714565467921),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04L : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,3537118876014220),(-10878787173485114,-5439393586742557),(0,7430714565467921),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,7430714565467921),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (782,1246,8,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,7074237752028440),(-5439393586742557,0),(0,7257986747951484),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨44784667081886976,[9, 6, 1, 8, 5]⟩,.terminal⟩,⟨⟨27272926956040960,[9, 6, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (782,1246,9,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,7074237752028440),(-5439393586742557,0),(0,7257958645489809),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,3537118876014220),(-5439393586742557,0),(0,7257958645489809),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,7257958645489809),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06RL : Box := [(9432317002704587,11790396253380733),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,7257958645489809),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06RLL : Box := [(9432317002704587,11790396253380733),(382008838609535774,396157314113592655),(3537118876014220,5305678314021330),(-5439393586742557,0),(0,7257958645489809),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit

def boxR06RLR : Box := [(9432317002704587,11790396253380733),(382008838609535774,396157314113592655),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7257958645489809),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06RLRL : Box := [(9432317002704587,11790396253380733),(382008838609535774,396157314113592655),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7257958645489809),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06RLRLL : Box := [(9432317002704587,10611356628042660),(382008838609535774,396157314113592655),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7257958645489809),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06RLRLLL : Box := [(9432317002704587,10611356628042660),(382008838609535774,396157314113592655),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7257958645489809),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR06RLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRLLL : EfficientHigh.check ruleR06RLRLLL boxR06RLRLLL = true := by decide +kernel

theorem areaR06RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLLL boxR06RLRLLL).symm.trans geometryR06RLRLLL) hit

def boxR06RLRLLR : Box := [(9432317002704587,10611356628042660),(382008838609535774,396157314113592655),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7257958645489809),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR06RLRLLRL : Box := [(9432317002704587,10611356628042660),(382008838609535774,396157314113592655),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7257958645489809),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR06RLRLLRLL : Box := [(9432317002704587,10611356628042660),(382008838609535774,396157314113592655),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,3628979322744904),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR06RLRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 3, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06RLRLLRLL : EfficientHigh.check ruleR06RLRLLRLL boxR06RLRLLRLL = true := by decide +kernel

theorem areaR06RLRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLLRLL boxR06RLRLLRLL).symm.trans geometryR06RLRLLRLL) hit

def boxR06RLRLLRLR : Box := [(9432317002704587,10611356628042660),(382008838609535774,396157314113592655),(5305678314021330,7074237752028440),(-5439393586742557,0),(3628979322744904,7257958645489809),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR06RLRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06RLRLLRLR : EfficientHigh.check ruleR06RLRLLRLR boxR06RLRLLRLR = true := by decide +kernel

theorem areaR06RLRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLLRLR boxR06RLRLLRLR).symm.trans geometryR06RLRLLRLR) hit

theorem areaR06RLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRLLRL 4 hit with left | right
  · exact areaR06RLRLLRLL p w left
  · exact areaR06RLRLLRLR p w right

def boxR06RLRLLRR : Box := [(9432317002704587,10611356628042660),(382008838609535774,396157314113592655),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7257958645489809),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RLRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRLLRR : EfficientHigh.check ruleR06RLRLLRR boxR06RLRLLRR = true := by decide +kernel

theorem areaR06RLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLLRR boxR06RLRLLRR).symm.trans geometryR06RLRLLRR) hit

theorem areaR06RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRLLR 8 hit with left | right
  · exact areaR06RLRLLRL p w left
  · exact areaR06RLRLLRR p w right

theorem areaR06RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRLL 7 hit with left | right
  · exact areaR06RLRLLL p w left
  · exact areaR06RLRLLR p w right

def boxR06RLRLR : Box := [(10611356628042660,11790396253380733),(382008838609535774,396157314113592655),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7257958645489809),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRLR : EfficientHigh.check ruleR06RLRLR boxR06RLRLR = true := by decide +kernel

theorem areaR06RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLR boxR06RLRLR).symm.trans geometryR06RLRLR) hit

theorem areaR06RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRL 0 hit with left | right
  · exact areaR06RLRLL p w left
  · exact areaR06RLRLR p w right

def boxR06RLRR : Box := [(9432317002704587,11790396253380733),(382008838609535774,396157314113592655),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7257958645489809),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR06RLRR : EfficientHigh.check ruleR06RLRR boxR06RLRR = true := by decide +kernel

theorem areaR06RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRR boxR06RLRR).symm.trans geometryR06RLRR) hit

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLR 6 hit with left | right
  · exact areaR06RLRL p w left
  · exact areaR06RLRR p w right

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(11790396253380733,14148475504056880),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,7257958645489809),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R06 : stationaryView.lookup (782,1246,10,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨46141859535617024,[6, 1, 8, 4, 12, 9]⟩,.terminal⟩,⟨⟨25915734502310912,[2, 1, 8, 4, 12, 9]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (782,1246,19,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08L : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,3537118876014220),(-5439393586742557,0),(0,8530632665628289),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08RL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08RLL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(3537118876014220,5305678314021330),(-5439393586742557,0),(0,8530632665628289),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit

def boxR08RLR : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08RLRL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08RLRLL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR08RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRLL : EfficientHigh.check ruleR08RLRLL boxR08RLRLL = true := by decide +kernel

theorem areaR08RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRLL boxR08RLRLL).symm.trans geometryR08RLRLL) hit

def boxR08RLRLR : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR08RLRLRL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08RLRLRLL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR08RLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRLRLL : EfficientHigh.check ruleR08RLRLRLL boxR08RLRLRLL = true := by decide +kernel

theorem areaR08RLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRLRLL boxR08RLRLRLL).symm.trans geometryR08RLRLRLL) hit

def boxR08RLRLRLR : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR08RLRLRLRL : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,4265316332814144),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR08RLRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 3, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRLRLRL : EfficientHigh.check ruleR08RLRLRLRL boxR08RLRLRLRL = true := by decide +kernel

theorem areaR08RLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRLRLRL boxR08RLRLRLRL).symm.trans geometryR08RLRLRLRL) hit

def boxR08RLRLRLRR : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(4265316332814144,8530632665628289),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR08RLRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08RLRLRLRR : EfficientHigh.check ruleR08RLRLRLRR boxR08RLRLRLRR = true := by decide +kernel

theorem areaR08RLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRLRLRR boxR08RLRLRLRR).symm.trans geometryR08RLRLRLRR) hit

theorem areaR08RLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRLRLR 4 hit with left | right
  · exact areaR08RLRLRLRL p w left
  · exact areaR08RLRLRLRR p w right

theorem areaR08RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRLRL 7 hit with left | right
  · exact areaR08RLRLRLL p w left
  · exact areaR08RLRLRLR p w right

def boxR08RLRLRR : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR08RLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRLRR : EfficientHigh.check ruleR08RLRLRR boxR08RLRLRR = true := by decide +kernel

theorem areaR08RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRLRR boxR08RLRLRR).symm.trans geometryR08RLRLRR) hit

theorem areaR08RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRLR 8 hit with left | right
  · exact areaR08RLRLRL p w left
  · exact areaR08RLRLRR p w right

theorem areaR08RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRL 7 hit with left | right
  · exact areaR08RLRLL p w left
  · exact areaR08RLRLR p w right

def boxR08RLRR : Box := [(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR08RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 3, 1, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 3 true) (.cut 2 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08RLRR : EfficientHigh.check ruleR08RLRR boxR08RLRR = true := by decide +kernel

theorem areaR08RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRR boxR08RLRR).symm.trans geometryR08RLRR) hit

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLR 6 hit with left | right
  · exact areaR08RLRL p w left
  · exact areaR08RLRR p w right

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(11790396253380733,14148475504056880),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R08 : stationaryView.lookup (782,1246,20,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,7074237752028440),(-5439393586742557,0),(2515972320915516,8610882487532388),(-5439393586742557,0),(8610882487532388,12775621911452304),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (782,1246,24,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,18864634005409174),(339563412097365133,353711887601422013),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,15338014455022994),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,15338014455022994),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10LL : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(0,3537118876014220),(-21757574346970227,-10878787173485114),(8610882487532388,15338014455022994),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit

def boxR10LR : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,15338014455022994),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10LRL : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,15338014455022994),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10LRLL : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,15338014455022994),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10LRLLL : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-10878787173485114),(8610882487532388,15338014455022994),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10LRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLLL : EfficientHigh.check ruleR10LRLLL boxR10LRLLL = true := by decide +kernel

theorem areaR10LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLL boxR10LRLLL).symm.trans geometryR10LRLLL) hit

def boxR10LRLLR : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,15338014455022994),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10LRLLRL : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,15338014455022994),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR10LRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLLRL : EfficientHigh.check ruleR10LRLLRL boxR10LRLLRL = true := by decide +kernel

theorem areaR10LRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLRL boxR10LRLLRL).symm.trans geometryR10LRLLRL) hit

def boxR10LRLLRR : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,15338014455022994),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR10LRLLRRL : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,15338014455022994),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR10LRLLRRLL : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15338014455022994),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR10LRLLRRLLL : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15338014455022994),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR10LRLLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLLRRLLL : EfficientHigh.check ruleR10LRLLRRLLL boxR10LRLLRRLLL = true := by decide +kernel

theorem areaR10LRLLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLRRLLL boxR10LRLLRRLLL).symm.trans geometryR10LRLLRRLLL) hit

def boxR10LRLLRRLLR : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15338014455022994),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR10LRLLRRLLRL : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15338014455022994),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR10LRLLRRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 8, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR10LRLLRRLLRL : EfficientHigh.check ruleR10LRLLRRLLRL boxR10LRLLRRLLRL = true := by decide +kernel

theorem areaR10LRLLRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLRRLLRL boxR10LRLLRRLLRL).symm.trans geometryR10LRLLRRLLRL) hit

def boxR10LRLLRRLLRR : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15338014455022994),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR10LRLLRRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLLRRLLRR : EfficientHigh.check ruleR10LRLLRRLLRR boxR10LRLLRRLLRR = true := by decide +kernel

theorem areaR10LRLLRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLRRLLRR boxR10LRLLRRLLRR).symm.trans geometryR10LRLLRRLLRR) hit

theorem areaR10LRLLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLLRRLLR 8 hit with left | right
  · exact areaR10LRLLRRLLRL p w left
  · exact areaR10LRLLRRLLRR p w right

theorem areaR10LRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLLRRLL 7 hit with left | right
  · exact areaR10LRLLRRLLL p w left
  · exact areaR10LRLLRRLLR p w right

def boxR10LRLLRRLR : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,15338014455022994),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR10LRLLRRLRL : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,15338014455022994),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR10LRLLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLLRRLRL : EfficientHigh.check ruleR10LRLLRRLRL boxR10LRLLRRLRL = true := by decide +kernel

theorem areaR10LRLLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLRRLRL boxR10LRLLRRLRL).symm.trans geometryR10LRLLRRLRL) hit

def boxR10LRLLRRLRR : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,15338014455022994),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR10LRLLRRLRRL : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,15338014455022994),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR10LRLLRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLLRRLRRL : EfficientHigh.check ruleR10LRLLRRLRRL boxR10LRLLRRLRRL = true := by decide +kernel

theorem areaR10LRLLRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLRRLRRL boxR10LRLLRRLRRL).symm.trans geometryR10LRLLRRLRRL) hit

def boxR10LRLLRRLRRR : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,15338014455022994),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR10LRLLRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLLRRLRRR : EfficientHigh.check ruleR10LRLLRRLRRR boxR10LRLLRRLRRR = true := by decide +kernel

theorem areaR10LRLLRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLRRLRRR boxR10LRLLRRLRRR).symm.trans geometryR10LRLLRRLRRR) hit

theorem areaR10LRLLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLLRRLRR 8 hit with left | right
  · exact areaR10LRLLRRLRRL p w left
  · exact areaR10LRLLRRLRRR p w right

theorem areaR10LRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLLRRLR 7 hit with left | right
  · exact areaR10LRLLRRLRL p w left
  · exact areaR10LRLLRRLRR p w right

theorem areaR10LRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLLRRL 3 hit with left | right
  · exact areaR10LRLLRRLL p w left
  · exact areaR10LRLLRRLR p w right

def boxR10LRLLRRR : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,15338014455022994),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR10LRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLLRRR : EfficientHigh.check ruleR10LRLLRRR boxR10LRLLRRR = true := by decide +kernel

theorem areaR10LRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLRRR boxR10LRLLRRR).symm.trans geometryR10LRLLRRR) hit

theorem areaR10LRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLLRR 8 hit with left | right
  · exact areaR10LRLLRRL p w left
  · exact areaR10LRLLRRR p w right

theorem areaR10LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLLR 7 hit with left | right
  · exact areaR10LRLLRL p w left
  · exact areaR10LRLLRR p w right

theorem areaR10LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLL 2 hit with left | right
  · exact areaR10LRLLL p w left
  · exact areaR10LRLLR p w right

def boxR10LRLR : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,15338014455022994),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done)

theorem geometryR10LRLR : EfficientHigh.check ruleR10LRLR boxR10LRLR = true := by decide +kernel

theorem areaR10LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLR boxR10LRLR).symm.trans geometryR10LRLR) hit

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRL 5 hit with left | right
  · exact areaR10LRLL p w left
  · exact areaR10LRLR p w right

def boxR10LRR : Box := [(11790396253380733,14148475504056880),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,15338014455022994),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 0 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,15338014455022994),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (782,1269,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,18864634005409174),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11L : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11LL : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(0,3537118876014220),(-10878787173485114,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit

def boxR11LR : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11LRL : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11LRLL : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11LRLLL : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(3537118876014220,5305678314021330),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11LRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LRLLL : EfficientHigh.check ruleR11LRLLL boxR11LRLLL = true := by decide +kernel

theorem areaR11LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLLL boxR11LRLLL).symm.trans geometryR11LRLLL) hit

def boxR11LRLLR : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11LRLLRL : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR11LRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LRLLRL : EfficientHigh.check ruleR11LRLLRL boxR11LRLLRL = true := by decide +kernel

theorem areaR11LRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLLRL boxR11LRLLRL).symm.trans geometryR11LRLLRL) hit

def boxR11LRLLRR : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR11LRLLRRL : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR11LRLLRRLL : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR11LRLLRRLLL : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR11LRLLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LRLLRRLLL : EfficientHigh.check ruleR11LRLLRRLLL boxR11LRLLRRLLL = true := by decide +kernel

theorem areaR11LRLLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLLRRLLL boxR11LRLLRRLLL).symm.trans geometryR11LRLLRRLLL) hit

def boxR11LRLLRRLLR : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR11LRLLRRLLRL : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR11LRLLRRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11LRLLRRLLRL : EfficientHigh.check ruleR11LRLLRRLLRL boxR11LRLLRRLLRL = true := by decide +kernel

theorem areaR11LRLLRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLLRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLLRRLLRL boxR11LRLLRRLLRL).symm.trans geometryR11LRLLRRLLRL) hit

def boxR11LRLLRRLLRR : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR11LRLLRRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LRLLRRLLRR : EfficientHigh.check ruleR11LRLLRRLLRR boxR11LRLLRRLLRR = true := by decide +kernel

theorem areaR11LRLLRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLLRRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLLRRLLRR boxR11LRLLRRLLRR).symm.trans geometryR11LRLLRRLLRR) hit

theorem areaR11LRLLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLLRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRLLRRLLR 8 hit with left | right
  · exact areaR11LRLLRRLLRL p w left
  · exact areaR11LRLLRRLLRR p w right

theorem areaR11LRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRLLRRLL 7 hit with left | right
  · exact areaR11LRLLRRLLL p w left
  · exact areaR11LRLLRRLLR p w right

def boxR11LRLLRRLR : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR11LRLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11LRLLRRLR : EfficientHigh.check ruleR11LRLLRRLR boxR11LRLLRRLR = true := by decide +kernel

theorem areaR11LRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLLRRLR boxR11LRLLRRLR).symm.trans geometryR11LRLLRRLR) hit

theorem areaR11LRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRLLRRL 5 hit with left | right
  · exact areaR11LRLLRRLL p w left
  · exact areaR11LRLLRRLR p w right

def boxR11LRLLRRR : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR11LRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LRLLRRR : EfficientHigh.check ruleR11LRLLRRR boxR11LRLLRRR = true := by decide +kernel

theorem areaR11LRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLLRRR boxR11LRLLRRR).symm.trans geometryR11LRLLRRR) hit

theorem areaR11LRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRLLRR 8 hit with left | right
  · exact areaR11LRLLRRL p w left
  · exact areaR11LRLLRRR p w right

theorem areaR11LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRLLR 7 hit with left | right
  · exact areaR11LRLLRL p w left
  · exact areaR11LRLLRR p w right

theorem areaR11LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRLL 2 hit with left | right
  · exact areaR11LRLLL p w left
  · exact areaR11LRLLR p w right

def boxR11LRLR : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11LRLRL : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(3537118876014220,5305678314021330),(-5439393586742557,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11LRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LRLRL : EfficientHigh.check ruleR11LRLRL boxR11LRLRL = true := by decide +kernel

theorem areaR11LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLRL boxR11LRLRL).symm.trans geometryR11LRLRL) hit

def boxR11LRLRR : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11LRLRRL : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR11LRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LRLRRL : EfficientHigh.check ruleR11LRLRRL boxR11LRLRRL = true := by decide +kernel

theorem areaR11LRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLRRL boxR11LRLRRL).symm.trans geometryR11LRLRRL) hit

def boxR11LRLRRR : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR11LRLRRRL : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR11LRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11LRLRRRL : EfficientHigh.check ruleR11LRLRRRL boxR11LRLRRRL = true := by decide +kernel

theorem areaR11LRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLRRRL boxR11LRLRRRL).symm.trans geometryR11LRLRRRL) hit

def boxR11LRLRRRR : Box := [(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR11LRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LRLRRRR : EfficientHigh.check ruleR11LRLRRRR boxR11LRLRRRR = true := by decide +kernel

theorem areaR11LRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLRRRR boxR11LRLRRRR).symm.trans geometryR11LRLRRRR) hit

theorem areaR11LRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRLRRR 8 hit with left | right
  · exact areaR11LRLRRRL p w left
  · exact areaR11LRLRRRR p w right

theorem areaR11LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRLRR 7 hit with left | right
  · exact areaR11LRLRRL p w left
  · exact areaR11LRLRRR p w right

theorem areaR11LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRLR 2 hit with left | right
  · exact areaR11LRLRL p w left
  · exact areaR11LRLRR p w right

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRL 3 hit with left | right
  · exact areaR11LRLL p w left
  · exact areaR11LRLR p w right

def boxR11LRR : Box := [(11790396253380733,14148475504056880),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 0 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (782,1269,12,0) = some boxR11 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0782B001
