import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0015B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(900188140430099,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,12915252234875239),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00L : Box := [(0,4716158501352293),(81353734148327062,82238013867330617),(0,7074237752028440),(-2719696793371279,0),(900188140430099,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,12915252234875239),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(900188140430099,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,12915252234875239),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00RL : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(900188140430099,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,10763067361203813),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(900188140430099,4305441243766194),(-5439393586742557,-2719696793371279),(10763067361203813,12915252234875239),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (15,1072,17,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(900190302157920,4305441243766194),(-2719696793371279,0),(8610882487532388,12916274732134637),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01L : Box := [(0,4716158501352293),(81353734148327062,82238013867330617),(0,7074237752028440),(-2719696793371279,0),(900190302157920,4305441243766194),(-2719696793371279,0),(8610882487532388,12916274732134637),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(900190302157920,4305441243766194),(-2719696793371279,0),(8610882487532388,12916274732134637),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01RL : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(900190302157920,4305441243766194),(-2719696793371279,0),(8610882487532388,10763578609833512),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 6, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(900190302157920,4305441243766194),(-2719696793371279,0),(10763578609833512,12916274732134637),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (15,1072,18,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4343963233538870,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02L : Box := [(0,4716158501352293),(81353734148327062,82238013867330617),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4343963233538870,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4343963233538870,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02RL : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4343963233538870,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02RLL : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4343963233538870,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit

def boxR02RLR : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4343963233538870,8610882487532388),(-5439393586742557,-2719696793371279),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02RLRL : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4343963233538870,6477422860535629),(-5439393586742557,-2719696793371279),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRL : EfficientHigh.check ruleR02RLRL boxR02RLRL = true := by decide +kernel

theorem areaR02RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRL boxR02RLRL).symm.trans geometryR02RLRL) hit

def boxR02RLRR : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6477422860535629,8610882487532388),(-5439393586742557,-2719696793371279),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02RLRRL : Box := [(0,4716158501352293),(82238013867330617,82680153726832394),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6477422860535629,8610882487532388),(-5439393586742557,-2719696793371279),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR02RLRRL : EfficientHigh.check ruleR02RLRRL boxR02RLRRL = true := by decide +kernel

theorem areaR02RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRL boxR02RLRRL).symm.trans geometryR02RLRRL) hit

def boxR02RLRRR : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6477422860535629,8610882487532388),(-5439393586742557,-2719696793371279),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02RLRRRL : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6477422860535629,8610882487532388),(-5439393586742557,-2719696793371279),(13992684042240130,14530864197710904),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02RLRRRLL : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6477422860535629,8610882487532388),(-5439393586742557,-2719696793371279),(13992684042240130,14261774119975517),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02RLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR02RLRRRLL : EfficientHigh.check ruleR02RLRRRLL boxR02RLRRRLL = true := by decide +kernel

theorem areaR02RLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRRLL boxR02RLRRRLL).symm.trans geometryR02RLRRRLL) hit

def boxR02RLRRRLR : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6477422860535629,8610882487532388),(-5439393586742557,-2719696793371279),(14261774119975517,14530864197710904),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02RLRRRLRL : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(0,3537118876014220),(-5439393586742557,-2719696793371279),(6477422860535629,8610882487532388),(-5439393586742557,-2719696793371279),(14261774119975517,14530864197710904),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02RLRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02RLRRRLRL : EfficientHigh.check ruleR02RLRRRLRL boxR02RLRRRLRL = true := by decide +kernel

theorem areaR02RLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRRLRL boxR02RLRRRLRL).symm.trans geometryR02RLRRRLRL) hit

def boxR02RLRRRLRR : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(6477422860535629,8610882487532388),(-5439393586742557,-2719696793371279),(14261774119975517,14530864197710904),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02RLRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR02RLRRRLRR : EfficientHigh.check ruleR02RLRRRLRR boxR02RLRRRLRR = true := by decide +kernel

theorem areaR02RLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRRLRR boxR02RLRRRLRR).symm.trans geometryR02RLRRRLRR) hit

theorem areaR02RLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRRRLR 2 hit with left | right
  · exact areaR02RLRRRLRL p w left
  · exact areaR02RLRRRLRR p w right

theorem areaR02RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRRRL 6 hit with left | right
  · exact areaR02RLRRRLL p w left
  · exact areaR02RLRRRLR p w right

def boxR02RLRRRR : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6477422860535629,8610882487532388),(-5439393586742557,-2719696793371279),(14530864197710904,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02RLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRRR : EfficientHigh.check ruleR02RLRRRR boxR02RLRRRR = true := by decide +kernel

theorem areaR02RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRRR boxR02RLRRRR).symm.trans geometryR02RLRRRR) hit

theorem areaR02RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRRR 6 hit with left | right
  · exact areaR02RLRRRL p w left
  · exact areaR02RLRRRR p w right

theorem areaR02RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRR 1 hit with left | right
  · exact areaR02RLRRL p w left
  · exact areaR02RLRRR p w right

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLR 4 hit with left | right
  · exact areaR02RLRL p w left
  · exact areaR02RLRR p w right

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4343963233538870,8610882487532388),(-5439393586742557,-2719696793371279),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (15,1072,19,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4945845905018874,8610882487532388),(-2719696793371279,0),(12916323731298582,16400817129646307),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03L : Box := [(0,4716158501352293),(81353734148327062,82238013867330617),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4945845905018874,8610882487532388),(-2719696793371279,0),(12916323731298582,16400817129646307),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4945845905018874,8610882487532388),(-2719696793371279,0),(12916323731298582,16400817129646307),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03RL : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4945845905018874,8610882487532388),(-2719696793371279,0),(12916323731298582,14658570430472444),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4945845905018874,8610882487532388),(-2719696793371279,0),(14658570430472444,16400817129646307),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (15,1072,20,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4497347189935824,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15368930765744967),(-2719696793371279,0),(0,2152720621883097)]

def boxR04L : Box := [(0,4716158501352293),(81353734148327062,82238013867330617),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4497347189935824,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15368930765744967),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4497347189935824,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15368930765744967),(-2719696793371279,0),(0,2152720621883097)]

def boxR04RL : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4497347189935824,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,14142627248521774),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 4, 7, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4497347189935824,8610882487532388),(-10878787173485114,-8159090380113836),(14142627248521774,15368930765744967),(-2719696793371279,0),(0,2152720621883097)]

def boxR04RRL : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4497347189935824,8610882487532388),(-10878787173485114,-8159090380113836),(14142627248521774,14755779007133370),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 8]⟩,.terminal⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit

def boxR04RRR : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4497347189935824,8610882487532388),(-10878787173485114,-8159090380113836),(14755779007133370,15368930765744967),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 7, 8]⟩,.terminal⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 6 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (15,1106,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(5264788668901432,8610882487532388),(-2719696793371279,0),(12916323731298582,15412037059650336),(-2719696793371279,0),(0,2152720621883097)]

def boxR05L : Box := [(0,4716158501352293),(81353734148327062,82238013867330617),(0,7074237752028440),(-8159090380113836,-5439393586742557),(5264788668901432,8610882487532388),(-2719696793371279,0),(12916323731298582,15412037059650336),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(5264788668901432,8610882487532388),(-2719696793371279,0),(12916323731298582,15412037059650336),(-2719696793371279,0),(0,2152720621883097)]

def boxR05RL : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(5264788668901432,8610882487532388),(-2719696793371279,0),(12916323731298582,14164180395474459),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 6, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(5264788668901432,8610882487532388),(-2719696793371279,0),(14164180395474459,15412037059650336),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 7]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (15,1106,13,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(900211919436131,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,12915206838590995),(-2719696793371279,0),(0,2152720621883097)]

def boxR06L : Box := [(0,4716158501352293),(81353734148327062,82238013867330617),(0,7074237752028440),(-2719696793371279,0),(900211919436131,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,12915206838590995),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(900211919436131,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,12915206838590995),(-2719696793371279,0),(0,2152720621883097)]

def boxR06RL : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(900211919436131,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,10763044663061691),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(900211919436131,4305441243766194),(-5439393586742557,-2719696793371279),(10763044663061691,12915206838590995),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 6, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (15,1106,17,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(900214081163952,4305441243766194),(-2719696793371279,0),(8610882487532388,12916233659306036),(-2719696793371279,0),(0,2152720621883097)]

def boxR07L : Box := [(0,4716158501352293),(81353734148327062,82238013867330617),(0,7074237752028440),(-2719696793371279,0),(900214081163952,4305441243766194),(-2719696793371279,0),(8610882487532388,12916233659306036),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(900214081163952,4305441243766194),(-2719696793371279,0),(8610882487532388,12916233659306036),(-2719696793371279,0),(0,2152720621883097)]

def boxR07RL : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(900214081163952,4305441243766194),(-2719696793371279,0),(8610882487532388,10763558073419212),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(900214081163952,4305441243766194),(-2719696793371279,0),(10763558073419212,12916233659306036),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 6, 7, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (15,1106,18,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(5189257898830876,8610882487532388),(-2719696793371279,0),(12916323731298582,16153789285765482),(-2719696793371279,0),(0,2152720621883097)]

def boxR08L : Box := [(0,4716158501352293),(81353734148327062,82238013867330617),(0,7074237752028440),(-5439393586742557,-2719696793371279),(5189257898830876,8610882487532388),(-2719696793371279,0),(12916323731298582,16153789285765482),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(5189257898830876,8610882487532388),(-2719696793371279,0),(12916323731298582,16153789285765482),(-2719696793371279,0),(0,2152720621883097)]

def boxR08RL : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(5189257898830876,8610882487532388),(-2719696793371279,0),(12916323731298582,14535056508532032),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 6, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(5189257898830876,8610882487532388),(-2719696793371279,0),(14535056508532032,16153789285765482),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (15,1106,21,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(81353734148327062,84890853024341283),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9149062643003162),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(320288799739185,4305441243766194)]

def boxR09L : Box := [(0,9432317002704587),(81353734148327062,84890853024341283),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,8879972565267775),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(320288799739185,4305441243766194)]

def boxR09LL : Box := [(0,9432317002704587),(81353734148327062,83122293586334172),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,8879972565267775),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(320288799739185,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 8, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit

def boxR09LR : Box := [(0,9432317002704587),(83122293586334172,84890853024341283),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,8879972565267775),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(320288799739185,4305441243766194)]

def boxR09LRL : Box := [(0,4716158501352293),(83122293586334172,84890853024341283),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,8879972565267775),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(320288799739185,4305441243766194)]

def boxR09LRLL : Box := [(0,4716158501352293),(83122293586334172,84890853024341283),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,8879972565267775),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(320288799739185,2312865021752689)]

def ruleR09LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 7, 8]⟩,.terminal⟩] .done

theorem geometryR09LRLL : EfficientHigh.check ruleR09LRLL boxR09LRLL = true := by decide +kernel

theorem areaR09LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLL boxR09LRLL).symm.trans geometryR09LRLL) hit

def boxR09LRLR : Box := [(0,4716158501352293),(83122293586334172,84890853024341283),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,8879972565267775),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(2312865021752689,4305441243766194)]

def ruleR09LRLR : FullHigh.Rule := .corner [⟨⟨11683665940308992,[8, 0, 2, 10, 1, 11, 6, 7]⟩,.terminal⟩,⟨⟨47236738190094080,[5, 1, 6, 4, 8, 0]⟩,.terminal⟩,⟨⟨13137189907524864,[0, 2, 1, 11, 6, 7, 8]⟩,.terminal⟩] .done

theorem geometryR09LRLR : EfficientHigh.check ruleR09LRLR boxR09LRLR = true := by decide +kernel

theorem areaR09LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLR boxR09LRLR).symm.trans geometryR09LRLR) hit

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRL 8 hit with left | right
  · exact areaR09LRLL p w left
  · exact areaR09LRLR p w right

def boxR09LRR : Box := [(4716158501352293,9432317002704587),(83122293586334172,84890853024341283),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,8879972565267775),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(320288799739185,4305441243766194)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 8, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 0 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,9432317002704587),(81353734148327062,84890853024341283),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8879972565267775,9149062643003162),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(320288799739185,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 8, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (15,2006,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(0,4716158501352293),(81353734148327062,82238013867330617),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(0,4716158501352293),(82238013867330617,82680153726832394),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit

def boxR10RR : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(12916323731298582,13992684042240130),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,0) .done .done) .done)

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit

def boxR10RRR : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(13992684042240130,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 7, 4]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (15,2119,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(0,4716158501352293),(81353734148327062,82238013867330617),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(0,4716158501352293),(82238013867330617,82680153726832394),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit

def boxR11RR : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(12916323731298582,13992684042240130),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RRLL : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(12916323731298582,13992684042240130),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RRLLL : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(12916323731298582,13454503886769356),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLLL : EfficientHigh.check ruleR11RRLLL boxR11RRLLL = true := by decide +kernel

theorem areaR11RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLL boxR11RRLLL).symm.trans geometryR11RRLLL) hit

def boxR11RRLLR : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(13454503886769356,13992684042240130),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RRLLRL : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(13454503886769356,13723593964504743),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11RRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,1) (.branch (0,3) (.branch (2,1) .done .done) .done) .done) .done)

theorem geometryR11RRLLRL : EfficientHigh.check ruleR11RRLLRL boxR11RRLLRL = true := by decide +kernel

theorem areaR11RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLRL boxR11RRLLRL).symm.trans geometryR11RRLLRL) hit

def boxR11RRLLRR : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(13723593964504743,13992684042240130),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RRLLRRL : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(13723593964504743,13992684042240130),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR11RRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLLRRL : EfficientHigh.check ruleR11RRLLRRL boxR11RRLLRRL = true := by decide +kernel

theorem areaR11RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLRRL boxR11RRLLRRL).symm.trans geometryR11RRLLRRL) hit

def boxR11RRLLRRR : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(13723593964504743,13992684042240130),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR11RRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 7]⟩,.terminal⟩] .done

theorem geometryR11RRLLRRR : EfficientHigh.check ruleR11RRLLRRR boxR11RRLLRRR = true := by decide +kernel

theorem areaR11RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLRRR boxR11RRLLRRR).symm.trans geometryR11RRLLRRR) hit

theorem areaR11RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLLRR 7 hit with left | right
  · exact areaR11RRLLRRL p w left
  · exact areaR11RRLLRRR p w right

theorem areaR11RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLLR 6 hit with left | right
  · exact areaR11RRLLRL p w left
  · exact areaR11RRLLRR p w right

theorem areaR11RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLL 6 hit with left | right
  · exact areaR11RRLLL p w left
  · exact areaR11RRLLR p w right

def boxR11RRLR : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(12916323731298582,13992684042240130),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RRLRL : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(12916323731298582,13454503886769356),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLRL : EfficientHigh.check ruleR11RRLRL boxR11RRLRL = true := by decide +kernel

theorem areaR11RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRL boxR11RRLRL).symm.trans geometryR11RRLRL) hit

def boxR11RRLRR : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(13454503886769356,13992684042240130),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RRLRRL : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(13454503886769356,13723593964504743),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11RRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,1) (.branch (0,3) (.branch (2,1) (.branch (2,3) .done .done) .done) .done) .done) .done)

theorem geometryR11RRLRRL : EfficientHigh.check ruleR11RRLRRL boxR11RRLRRL = true := by decide +kernel

theorem areaR11RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRRL boxR11RRLRRL).symm.trans geometryR11RRLRRL) hit

def boxR11RRLRRR : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(13723593964504743,13992684042240130),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11RRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 7, 4]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11RRLRRR : EfficientHigh.check ruleR11RRLRRR boxR11RRLRRR = true := by decide +kernel

theorem areaR11RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRRR boxR11RRLRRR).symm.trans geometryR11RRLRRR) hit

theorem areaR11RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLRR 6 hit with left | right
  · exact areaR11RRLRRL p w left
  · exact areaR11RRLRRR p w right

theorem areaR11RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLR 6 hit with left | right
  · exact areaR11RRLRL p w left
  · exact areaR11RRLRR p w right

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRL 5 hit with left | right
  · exact areaR11RRLL p w left
  · exact areaR11RRLR p w right

def boxR11RRR : Box := [(0,4716158501352293),(82680153726832394,83122293586334172),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(13992684042240130,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (15,2119,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(8610882487532388,15170675104388714),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (15,2393,9,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(8610882487532388,15170510813074308),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (15,2393,10,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(99039328528398163,106113566280426603),(0,3537118876014220),(-7099650993692243,-5439393586742557),(12916323731298582,13675340236369276),(-5439393586742557,-3342948504651200),(13230066819195363,14717761420518960),(-3163440788111736,0),(3140479635771549,4305441243766194)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (15,2401,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(0,7074237752028440),(-16318180760227671,-13598483966856393),(13992684042240130,14173771981816848),(-15313896057722559,-10878787173485114),(15345791631147507,17221764975064777),(-8593072012014034,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (15,2471,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0015B001
