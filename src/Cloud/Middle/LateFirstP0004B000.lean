import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0004B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-3275611403598698,0),(-21757574346970227,-16318180760227671),(4305441243766194,8114671557133065),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (4,90,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨27278209657406976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨44779384380520960,[2, 10, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (4,90,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR02RL : Box := [(4716158501352293,7074237752028440),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR02RRL : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit

def boxR02RRR : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR02RRRL : Box := [(7074237752028440,9432317002704587),(0,7074237752028440),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR02RRRLL : Box := [(7074237752028440,8253277377366513),(0,7074237752028440),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR02RRRLL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RRRLL : EfficientHigh.check ruleR02RRRLL boxR02RRRLL = true := by decide +kernel

theorem areaR02RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLL boxR02RRRLL).symm.trans geometryR02RRRLL) hit

def boxR02RRRLR : Box := [(8253277377366513,9432317002704587),(0,7074237752028440),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR02RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR02RRRLR : EfficientHigh.check ruleR02RRRLR boxR02RRRLR = true := by decide +kernel

theorem areaR02RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLR boxR02RRRLR).symm.trans geometryR02RRRLR) hit

theorem areaR02RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRL 0 hit with left | right
  · exact areaR02RRRLL p w left
  · exact areaR02RRRLR p w right

def boxR02RRRR : Box := [(7074237752028440,9432317002704587),(7074237752028440,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR02RRRRL : Box := [(7074237752028440,8253277377366513),(7074237752028440,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR02RRRRL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RRRRL : EfficientHigh.check ruleR02RRRRL boxR02RRRRL = true := by decide +kernel

theorem areaR02RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRL boxR02RRRRL).symm.trans geometryR02RRRRL) hit

def boxR02RRRRR : Box := [(8253277377366513,9432317002704587),(7074237752028440,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR02RRRRR : FullHigh.Rule := .corner [⟨⟨62477439860510976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨9580154177416960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RRRRR : EfficientHigh.check ruleR02RRRRR boxR02RRRRR = true := by decide +kernel

theorem areaR02RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRR boxR02RRRRR).symm.trans geometryR02RRRRR) hit

theorem areaR02RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRR 0 hit with left | right
  · exact areaR02RRRRL p w left
  · exact areaR02RRRRR p w right

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRR 1 hit with left | right
  · exact areaR02RRRL p w left
  · exact areaR02RRRR p w right

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 4 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 0 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (4,90,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-2519213471495343,0),(-16318180760227671,-10878787173485114),(4305441243766194,7425052279728420),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-2519213471495343,-1259606735747672),(-16318180760227671,-10878787173485114),(4305441243766194,7425052279728420),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1259606735747672,0),(-16318180760227671,-10878787173485114),(4305441243766194,7425052279728420),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR03RL : Box := [(4716158501352293,7074237752028440),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1259606735747672,0),(-16318180760227671,-10878787173485114),(4305441243766194,7425052279728420),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1259606735747672,0),(-16318180760227671,-10878787173485114),(4305441243766194,7425052279728420),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR03RRL : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1259606735747672,-629803367873836),(-16318180760227671,-10878787173485114),(4305441243766194,7425052279728420),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit

def boxR03RRR : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-629803367873836,0),(-16318180760227671,-10878787173485114),(4305441243766194,7425052279728420),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR03RRRL : Box := [(7074237752028440,9432317002704587),(0,7074237752028440),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-629803367873836,0),(-16318180760227671,-10878787173485114),(4305441243766194,7425052279728420),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR03RRRLL : Box := [(7074237752028440,8253277377366513),(0,7074237752028440),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-629803367873836,0),(-16318180760227671,-10878787173485114),(4305441243766194,7425052279728420),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR03RRRLL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03RRRLL : EfficientHigh.check ruleR03RRRLL boxR03RRRLL = true := by decide +kernel

theorem areaR03RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRLL boxR03RRRLL).symm.trans geometryR03RRRLL) hit

def boxR03RRRLR : Box := [(8253277377366513,9432317002704587),(0,7074237752028440),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-629803367873836,0),(-16318180760227671,-10878787173485114),(4305441243766194,7425052279728420),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR03RRRLR : FullHigh.Rule := .corner [⟨⟨62477439860510976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨9580154177416960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03RRRLR : EfficientHigh.check ruleR03RRRLR boxR03RRRLR = true := by decide +kernel

theorem areaR03RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRLR boxR03RRRLR).symm.trans geometryR03RRRLR) hit

theorem areaR03RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRL 0 hit with left | right
  · exact areaR03RRRLL p w left
  · exact areaR03RRRLR p w right

def boxR03RRRR : Box := [(7074237752028440,9432317002704587),(7074237752028440,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-629803367873836,0),(-16318180760227671,-10878787173485114),(4305441243766194,7425052279728420),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR03RRRRL : Box := [(7074237752028440,8253277377366513),(7074237752028440,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-629803367873836,0),(-16318180760227671,-10878787173485114),(4305441243766194,7425052279728420),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR03RRRRL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03RRRRL : EfficientHigh.check ruleR03RRRRL boxR03RRRRL = true := by decide +kernel

theorem areaR03RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRL boxR03RRRRL).symm.trans geometryR03RRRRL) hit

def boxR03RRRRR : Box := [(8253277377366513,9432317002704587),(7074237752028440,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-629803367873836,0),(-16318180760227671,-10878787173485114),(4305441243766194,7425052279728420),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR03RRRRR : FullHigh.Rule := .corner [⟨⟨62477439860510976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨9580154177416960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03RRRRR : EfficientHigh.check ruleR03RRRRR boxR03RRRRR = true := by decide +kernel

theorem areaR03RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRR boxR03RRRRR).symm.trans geometryR03RRRRR) hit

theorem areaR03RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRR 0 hit with left | right
  · exact areaR03RRRRL p w left
  · exact areaR03RRRRR p w right

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRR 1 hit with left | right
  · exact areaR03RRRL p w left
  · exact areaR03RRRR p w right

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 4 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 0 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (4,90,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨53655513851235584,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨18402080186692352,[2, 10, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (4,90,6,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05RL : Box := [(4716158501352293,7074237752028440),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05RRL : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit

def boxR05RRR : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05RRRL : Box := [(7074237752028440,9432317002704587),(0,7074237752028440),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05RRRL : FullHigh.Rule := .corner [⟨⟨52144844088067584,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨19912749949860352,[2, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR05RRRL : EfficientHigh.check ruleR05RRRL boxR05RRRL = true := by decide +kernel

theorem areaR05RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRL boxR05RRRL).symm.trans geometryR05RRRL) hit

def boxR05RRRR : Box := [(7074237752028440,9432317002704587),(7074237752028440,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05RRRRL : Box := [(7074237752028440,8253277377366513),(7074237752028440,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05RRRRL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RRRRL : EfficientHigh.check ruleR05RRRRL boxR05RRRRL = true := by decide +kernel

theorem areaR05RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRL boxR05RRRRL).symm.trans geometryR05RRRRL) hit

def boxR05RRRRR : Box := [(8253277377366513,9432317002704587),(7074237752028440,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05RRRRR : FullHigh.Rule := .corner [⟨⟨62477439860510976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨9580154177416960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RRRRR : EfficientHigh.check ruleR05RRRRR boxR05RRRRR = true := by decide +kernel

theorem areaR05RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRR boxR05RRRRR).symm.trans geometryR05RRRRR) hit

theorem areaR05RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRRR 0 hit with left | right
  · exact areaR05RRRRL p w left
  · exact areaR05RRRRR p w right

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRR 1 hit with left | right
  · exact areaR05RRRL p w left
  · exact areaR05RRRR p w right

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 4 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 0 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (4,90,7,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR06RL : Box := [(4716158501352293,7074237752028440),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR06RRL : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit

def boxR06RRR : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR06RRRL : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(14148475504056880,21222713256085320),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR06RRRLL : Box := [(7074237752028440,8253277377366513),(0,14148475504056880),(14148475504056880,21222713256085320),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR06RRRLL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RRRLL : EfficientHigh.check ruleR06RRRLL boxR06RRRLL = true := by decide +kernel

theorem areaR06RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLL boxR06RRRLL).symm.trans geometryR06RRRLL) hit

def boxR06RRRLR : Box := [(8253277377366513,9432317002704587),(0,14148475504056880),(14148475504056880,21222713256085320),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR06RRRLR : FullHigh.Rule := .corner [⟨⟨62477439860510976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨9580154177416960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RRRLR : EfficientHigh.check ruleR06RRRLR boxR06RRRLR = true := by decide +kernel

theorem areaR06RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLR boxR06RRRLR).symm.trans geometryR06RRRLR) hit

theorem areaR06RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRL 0 hit with left | right
  · exact areaR06RRRLL p w left
  · exact areaR06RRRLR p w right

def boxR06RRRR : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(21222713256085320,28296951008113761),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR06RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 7, 4, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRR : EfficientHigh.check ruleR06RRRR boxR06RRRR = true := by decide +kernel

theorem areaR06RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRR boxR06RRRR).symm.trans geometryR06RRRR) hit

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRR 2 hit with left | right
  · exact areaR06RRRL p w left
  · exact areaR06RRRR p w right

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 4 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 0 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (4,90,8,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR07RL : Box := [(4716158501352293,7074237752028440),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR07RRL : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit

def boxR07RRR : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR07RRRL : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(14148475504056880,21222713256085320),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR07RRRLL : Box := [(7074237752028440,8253277377366513),(0,14148475504056880),(14148475504056880,21222713256085320),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR07RRRLL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07RRRLL : EfficientHigh.check ruleR07RRRLL boxR07RRRLL = true := by decide +kernel

theorem areaR07RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRLL boxR07RRRLL).symm.trans geometryR07RRRLL) hit

def boxR07RRRLR : Box := [(8253277377366513,9432317002704587),(0,14148475504056880),(14148475504056880,21222713256085320),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR07RRRLR : FullHigh.Rule := .corner [⟨⟨62477439860510976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨9580154177416960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07RRRLR : EfficientHigh.check ruleR07RRRLR boxR07RRRLR = true := by decide +kernel

theorem areaR07RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRLR boxR07RRRLR).symm.trans geometryR07RRRLR) hit

theorem areaR07RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRRL 0 hit with left | right
  · exact areaR07RRRLL p w left
  · exact areaR07RRRLR p w right

def boxR07RRRR : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(21222713256085320,28296951008113761),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR07RRRRL : Box := [(7074237752028440,8253277377366513),(0,14148475504056880),(21222713256085320,28296951008113761),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR07RRRRL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07RRRRL : EfficientHigh.check ruleR07RRRRL boxR07RRRRL = true := by decide +kernel

theorem areaR07RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRRL boxR07RRRRL).symm.trans geometryR07RRRRL) hit

def boxR07RRRRR : Box := [(8253277377366513,9432317002704587),(0,14148475504056880),(21222713256085320,28296951008113761),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR07RRRRR : FullHigh.Rule := .corner [⟨⟨62477439860510976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨9580154177416960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07RRRRR : EfficientHigh.check ruleR07RRRRR boxR07RRRRR = true := by decide +kernel

theorem areaR07RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRRR boxR07RRRRR).symm.trans geometryR07RRRRR) hit

theorem areaR07RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRRR 0 hit with left | right
  · exact areaR07RRRRL p w left
  · exact areaR07RRRRR p w right

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRR 2 hit with left | right
  · exact areaR07RRRL p w left
  · exact areaR07RRRR p w right

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 4 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 0 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (4,90,9,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR08RL : Box := [(4716158501352293,7074237752028440),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR08RRL : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit

def boxR08RRR : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 6, 10, 1, 7, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,0) .done .done))

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 4 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 0 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (4,90,10,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR09RL : Box := [(4716158501352293,7074237752028440),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit

def boxR09RR : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR09RRL : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit

def boxR09RRR : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR09RRRL : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(14148475504056880,21222713256085320),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR09RRRLL : Box := [(7074237752028440,8253277377366513),(0,14148475504056880),(14148475504056880,21222713256085320),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR09RRRLL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RRRLL : EfficientHigh.check ruleR09RRRLL boxR09RRRLL = true := by decide +kernel

theorem areaR09RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLL boxR09RRRLL).symm.trans geometryR09RRRLL) hit

def boxR09RRRLR : Box := [(8253277377366513,9432317002704587),(0,14148475504056880),(14148475504056880,21222713256085320),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR09RRRLR : FullHigh.Rule := .corner [⟨⟨62477439860510976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨9580154177416960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RRRLR : EfficientHigh.check ruleR09RRRLR boxR09RRRLR = true := by decide +kernel

theorem areaR09RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLR boxR09RRRLR).symm.trans geometryR09RRRLR) hit

theorem areaR09RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRL 0 hit with left | right
  · exact areaR09RRRLL p w left
  · exact areaR09RRRLR p w right

def boxR09RRRR : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(21222713256085320,28296951008113761),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR09RRRRL : Box := [(7074237752028440,8253277377366513),(0,14148475504056880),(21222713256085320,28296951008113761),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR09RRRRL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RRRRL : EfficientHigh.check ruleR09RRRRL boxR09RRRRL = true := by decide +kernel

theorem areaR09RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRL boxR09RRRRL).symm.trans geometryR09RRRRL) hit

def boxR09RRRRR : Box := [(8253277377366513,9432317002704587),(0,14148475504056880),(21222713256085320,28296951008113761),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR09RRRRR : FullHigh.Rule := .corner [⟨⟨62477439860510976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨9580154177416960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RRRRR : EfficientHigh.check ruleR09RRRRR boxR09RRRRR = true := by decide +kernel

theorem areaR09RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRR boxR09RRRRR).symm.trans geometryR09RRRRR) hit

theorem areaR09RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRR 0 hit with left | right
  · exact areaR09RRRRL p w left
  · exact areaR09RRRRR p w right

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRR 2 hit with left | right
  · exact areaR09RRRL p w left
  · exact areaR09RRRR p w right

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 4 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 0 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (4,90,11,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10RL : Box := [(4716158501352293,7074237752028440),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit

def boxR10RR : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10RRL : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit

def boxR10RRR : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10RRRL : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(14148475504056880,21222713256085320),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10RRRLL : Box := [(7074237752028440,8253277377366513),(0,14148475504056880),(14148475504056880,21222713256085320),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR10RRRLL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RRRLL : EfficientHigh.check ruleR10RRRLL boxR10RRRLL = true := by decide +kernel

theorem areaR10RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLL boxR10RRRLL).symm.trans geometryR10RRRLL) hit

def boxR10RRRLR : Box := [(8253277377366513,9432317002704587),(0,14148475504056880),(14148475504056880,21222713256085320),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR10RRRLR : FullHigh.Rule := .corner [⟨⟨62477439860510976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨9580154177416960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RRRLR : EfficientHigh.check ruleR10RRRLR boxR10RRRLR = true := by decide +kernel

theorem areaR10RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLR boxR10RRRLR).symm.trans geometryR10RRRLR) hit

theorem areaR10RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRL 0 hit with left | right
  · exact areaR10RRRLL p w left
  · exact areaR10RRRLR p w right

def boxR10RRRR : Box := [(7074237752028440,9432317002704587),(0,14148475504056880),(21222713256085320,28296951008113761),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10RRRRL : Box := [(7074237752028440,8253277377366513),(0,14148475504056880),(21222713256085320,28296951008113761),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR10RRRRL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RRRRL : EfficientHigh.check ruleR10RRRRL boxR10RRRRL = true := by decide +kernel

theorem areaR10RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRRL boxR10RRRRL).symm.trans geometryR10RRRRL) hit

def boxR10RRRRR : Box := [(8253277377366513,9432317002704587),(0,14148475504056880),(21222713256085320,28296951008113761),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR10RRRRR : FullHigh.Rule := .corner [⟨⟨62477439860510976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨9580154177416960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RRRRR : EfficientHigh.check ruleR10RRRRR boxR10RRRRR = true := by decide +kernel

theorem areaR10RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRRR boxR10RRRRR).symm.trans geometryR10RRRRR) hit

theorem areaR10RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRR 0 hit with left | right
  · exact areaR10RRRRL p w left
  · exact areaR10RRRRR p w right

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRR 2 hit with left | right
  · exact areaR10RRRL p w left
  · exact areaR10RRRR p w right

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 4 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 0 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (4,90,12,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 6, 10, 1, 7, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (4,90,13,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨62827805753578240,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨9229788284349696,[10, 1, 7, 4, 0, 2]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (4,90,14,0) = some boxR12 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0004B000
