import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0535B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨38294586272134144,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨33763007765793792,[2, 7, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (535,62,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8534530260889800)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8534530260889800)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8534530260889800)]

def boxR01RL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8534530260889800)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(7074237752028440,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8534530260889800)]

def boxR01RRL : Box := [(7074237752028440,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8534530260889800)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨64303548797150976,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨7754045240776960,[2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit

def boxR01RRR : Box := [(7074237752028440,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8534530260889800)]

def boxR01RRRL : Box := [(7074237752028440,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4267265130444900)]

def ruleR01RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 0 5 true (.side 3 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (2,0) .done .done) .done) .done)

theorem geometryR01RRRL : EfficientHigh.check ruleR01RRRL boxR01RRRL = true := by decide +kernel

theorem areaR01RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRL boxR01RRRL).symm.trans geometryR01RRRL) hit

def boxR01RRRR : Box := [(7074237752028440,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(4267265130444900,8534530260889800)]

def ruleR01RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01RRRR : EfficientHigh.check ruleR01RRRR boxR01RRRR = true := by decide +kernel

theorem areaR01RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRR boxR01RRRR).symm.trans geometryR01RRRR) hit

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRR 8 hit with left | right
  · exact areaR01RRRL p w left
  · exact areaR01RRRR p w right

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 4 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (535,62,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,5439393586742556),(0,7595426696223578)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨35710260697123072,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨36347333340804864,[2, 7, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (535,62,4,0) = some boxR02 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0535B000
