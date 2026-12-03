import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0334B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(0,7074237752028440),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR00L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(0,7074237752028440),(1359848396685639,2719696793371278),(2152720621883097,2690900777353871),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(0,7074237752028440),(1359848396685639,2719696793371278),(2690900777353871,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR00RL : Box := [(9432317002704587,10611356628042660),(134410517288540364,141484755040568805),(0,7074237752028440),(1359848396685639,2719696793371278),(2690900777353871,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(10611356628042660,11790396253380733),(134410517288540364,141484755040568805),(0,7074237752028440),(1359848396685639,2719696793371278),(2690900777353871,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR00RRL : Box := [(10611356628042660,11790396253380733),(134410517288540364,141484755040568805),(0,7074237752028440),(1359848396685639,2039772595028458),(2690900777353871,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR00RRLL : Box := [(10611356628042660,11790396253380733),(134410517288540364,141484755040568805),(0,7074237752028440),(1359848396685639,2039772595028458),(2690900777353871,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00RRLL : FullHigh.Rule := .corner [⟨⟨50124268508247040,[0, 8, 3, 1, 4, 12]⟩,.terminal⟩,⟨⟨21933325529680896,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RRLL : EfficientHigh.check ruleR00RRLL boxR00RRLL = true := by decide +kernel

theorem areaR00RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLL boxR00RRLL).symm.trans geometryR00RRLL) hit

def boxR00RRLR : Box := [(10611356628042660,11790396253380733),(134410517288540364,141484755040568805),(0,7074237752028440),(1359848396685639,2039772595028458),(2690900777353871,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RRLRL : Box := [(10611356628042660,11790396253380733),(134410517288540364,141484755040568805),(0,7074237752028440),(1359848396685639,1699810495857048),(2690900777353871,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RRLRLL : Box := [(10611356628042660,11790396253380733),(134410517288540364,141484755040568805),(0,7074237752028440),(1359848396685639,1699810495857048),(2690900777353871,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RRLRLLL : Box := [(10611356628042660,11790396253380733),(134410517288540364,141484755040568805),(0,7074237752028440),(1359848396685639,1699810495857048),(2690900777353871,2959990855089258),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RRLRLLL : EfficientHigh.check ruleR00RRLRLLL boxR00RRLRLLL = true := by decide +kernel

theorem areaR00RRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLRLLL boxR00RRLRLLL).symm.trans geometryR00RRLRLLL) hit

def boxR00RRLRLLR : Box := [(10611356628042660,11790396253380733),(134410517288540364,141484755040568805),(0,7074237752028440),(1359848396685639,1699810495857048),(2959990855089258,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RRLRLLRL : Box := [(10611356628042660,11790396253380733),(134410517288540364,137947636164554584),(0,7074237752028440),(1359848396685639,1699810495857048),(2959990855089258,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RRLRLLRLL : Box := [(10611356628042660,11200876440711696),(134410517288540364,137947636164554584),(0,7074237752028440),(1359848396685639,1699810495857048),(2959990855089258,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RRLRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RRLRLLRLL : EfficientHigh.check ruleR00RRLRLLRLL boxR00RRLRLLRLL = true := by decide +kernel

theorem areaR00RRLRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLRLLRLL boxR00RRLRLLRLL).symm.trans geometryR00RRLRLLRLL) hit

def boxR00RRLRLLRLR : Box := [(11200876440711696,11790396253380733),(134410517288540364,137947636164554584),(0,7074237752028440),(1359848396685639,1699810495857048),(2959990855089258,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RRLRLLRLRL : Box := [(11200876440711696,11790396253380733),(134410517288540364,137947636164554584),(0,3537118876014220),(1359848396685639,1699810495857048),(2959990855089258,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RRLRLLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RRLRLLRLRL : EfficientHigh.check ruleR00RRLRLLRLRL boxR00RRLRLLRLRL = true := by decide +kernel

theorem areaR00RRLRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLRLLRLRL boxR00RRLRLLRLRL).symm.trans geometryR00RRLRLLRLRL) hit

def boxR00RRLRLLRLRR : Box := [(11200876440711696,11790396253380733),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(1359848396685639,1699810495857048),(2959990855089258,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RRLRLLRLRRL : Box := [(11200876440711696,11790396253380733),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(1359848396685639,1699810495857048),(2959990855089258,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR00RRLRLLRLRRL : FullHigh.Rule := .corner [⟨⟨29367038064606208,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨13037927761263360,[8, 3, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨29652628212058368,[4, 0, 8, 3, 10, 1]⟩,.terminal⟩] .done

theorem geometryR00RRLRLLRLRRL : EfficientHigh.check ruleR00RRLRLLRLRRL boxR00RRLRLLRLRRL = true := by decide +kernel

theorem areaR00RRLRLLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRLLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLRLLRLRRL boxR00RRLRLLRLRRL).symm.trans geometryR00RRLRLLRLRRL) hit

def boxR00RRLRLLRLRRR : Box := [(11200876440711696,11790396253380733),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(1359848396685639,1699810495857048),(2959990855089258,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00RRLRLLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLRLLRLRRR : EfficientHigh.check ruleR00RRLRLLRLRRR boxR00RRLRLLRLRRR = true := by decide +kernel

theorem areaR00RRLRLLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRLLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLRLLRLRRR boxR00RRLRLLRLRRR).symm.trans geometryR00RRLRLLRLRRR) hit

theorem areaR00RRLRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRLLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLRLLRLRR 7 hit with left | right
  · exact areaR00RRLRLLRLRRL p w left
  · exact areaR00RRLRLLRLRRR p w right

theorem areaR00RRLRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLRLLRLR 2 hit with left | right
  · exact areaR00RRLRLLRLRL p w left
  · exact areaR00RRLRLLRLRR p w right

theorem areaR00RRLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLRLLRL 0 hit with left | right
  · exact areaR00RRLRLLRLL p w left
  · exact areaR00RRLRLLRLR p w right

def boxR00RRLRLLRR : Box := [(10611356628042660,11790396253380733),(137947636164554584,141484755040568805),(0,7074237752028440),(1359848396685639,1699810495857048),(2959990855089258,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RRLRLLRRL : Box := [(10611356628042660,11200876440711696),(137947636164554584,141484755040568805),(0,7074237752028440),(1359848396685639,1699810495857048),(2959990855089258,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RRLRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RRLRLLRRL : EfficientHigh.check ruleR00RRLRLLRRL boxR00RRLRLLRRL = true := by decide +kernel

theorem areaR00RRLRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLRLLRRL boxR00RRLRLLRRL).symm.trans geometryR00RRLRLLRRL) hit

def boxR00RRLRLLRRR : Box := [(11200876440711696,11790396253380733),(137947636164554584,141484755040568805),(0,7074237752028440),(1359848396685639,1699810495857048),(2959990855089258,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RRLRLLRRRL : Box := [(11200876440711696,11790396253380733),(137947636164554584,141484755040568805),(0,3537118876014220),(1359848396685639,1699810495857048),(2959990855089258,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RRLRLLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RRLRLLRRRL : EfficientHigh.check ruleR00RRLRLLRRRL boxR00RRLRLLRRRL = true := by decide +kernel

theorem areaR00RRLRLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLRLLRRRL boxR00RRLRLLRRRL).symm.trans geometryR00RRLRLLRRRL) hit

def boxR00RRLRLLRRRR : Box := [(11200876440711696,11790396253380733),(137947636164554584,141484755040568805),(3537118876014220,7074237752028440),(1359848396685639,1699810495857048),(2959990855089258,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RRLRLLRRRRL : Box := [(11200876440711696,11790396253380733),(137947636164554584,141484755040568805),(3537118876014220,7074237752028440),(1359848396685639,1699810495857048),(2959990855089258,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR00RRLRLLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done (.branch (2,1) .done .done)))

theorem geometryR00RRLRLLRRRRL : EfficientHigh.check ruleR00RRLRLLRRRRL boxR00RRLRLLRRRRL = true := by decide +kernel

theorem areaR00RRLRLLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRLLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLRLLRRRRL boxR00RRLRLLRRRRL).symm.trans geometryR00RRLRLLRRRRL) hit

def boxR00RRLRLLRRRRR : Box := [(11200876440711696,11790396253380733),(137947636164554584,141484755040568805),(3537118876014220,7074237752028440),(1359848396685639,1699810495857048),(2959990855089258,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00RRLRLLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLRLLRRRRR : EfficientHigh.check ruleR00RRLRLLRRRRR boxR00RRLRLLRRRRR = true := by decide +kernel

theorem areaR00RRLRLLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRLLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLRLLRRRRR boxR00RRLRLLRRRRR).symm.trans geometryR00RRLRLLRRRRR) hit

theorem areaR00RRLRLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRLLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLRLLRRRR 7 hit with left | right
  · exact areaR00RRLRLLRRRRL p w left
  · exact areaR00RRLRLLRRRRR p w right

theorem areaR00RRLRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLRLLRRR 2 hit with left | right
  · exact areaR00RRLRLLRRRL p w left
  · exact areaR00RRLRLLRRRR p w right

theorem areaR00RRLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLRLLRR 0 hit with left | right
  · exact areaR00RRLRLLRRL p w left
  · exact areaR00RRLRLLRRR p w right

theorem areaR00RRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLRLLR 1 hit with left | right
  · exact areaR00RRLRLLRL p w left
  · exact areaR00RRLRLLRR p w right

theorem areaR00RRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLRLL 4 hit with left | right
  · exact areaR00RRLRLLL p w left
  · exact areaR00RRLRLLR p w right

def boxR00RRLRLR : Box := [(10611356628042660,11790396253380733),(134410517288540364,141484755040568805),(0,7074237752028440),(1359848396685639,1699810495857048),(2690900777353871,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00RRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00RRLRLR : EfficientHigh.check ruleR00RRLRLR boxR00RRLRLR = true := by decide +kernel

theorem areaR00RRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLRLR boxR00RRLRLR).symm.trans geometryR00RRLRLR) hit

theorem areaR00RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLRL 8 hit with left | right
  · exact areaR00RRLRLL p w left
  · exact areaR00RRLRLR p w right

def boxR00RRLRR : Box := [(10611356628042660,11790396253380733),(134410517288540364,141484755040568805),(0,7074237752028440),(1699810495857048,2039772595028458),(2690900777353871,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RRLRR : EfficientHigh.check ruleR00RRLRR boxR00RRLRR = true := by decide +kernel

theorem areaR00RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLRR boxR00RRLRR).symm.trans geometryR00RRLRR) hit

theorem areaR00RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLR 3 hit with left | right
  · exact areaR00RRLRL p w left
  · exact areaR00RRLRR p w right

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRL 7 hit with left | right
  · exact areaR00RRLL p w left
  · exact areaR00RRLR p w right

def boxR00RRR : Box := [(10611356628042660,11790396253380733),(134410517288540364,141484755040568805),(0,7074237752028440),(2039772595028458,2719696793371278),(2690900777353871,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 3 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 0 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (334,193,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(0,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2959990855089258,3229080932824645),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,0) .done (.branch (1,3) (.branch (2,1) (.branch (2,3) .done .done) .done) .done)) .done)

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (334,238,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(0,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2959990855089258,3229080932824645),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨3367508999893248,[4, 0, 8, 2, 5, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨32413029703706624,[0, 8, 2, 3, 1, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨20441955816292096,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨3613768376907264,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨12221331141128704,[0, 8, 5, 1, 6, 4]⟩,.terminal⟩] (.branch (0,0) (.branch (1,1) .done (.branch (1,0) (.branch (0,1) .done .done) .done)) .done)

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (334,238,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3518894414317370,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨19256420442180352,[9, 8, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨52801173595747584,[0, 9, 8, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (334,250,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3518893693741430,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨21410673874001664,[0, 8, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨13534706154404864,[9, 8, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨37112214009521408,[0, 9, 8, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (334,251,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(15917034942063990,16506554754733027),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(0,1359848396685639),(2959990855089258,3229080932824645),(-5439393586742557,-4079545190056918),(4305441243766194,4574531321501581),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR05L : Box := [(15917034942063990,16506554754733027),(137947636164554584,139716195602561694),(7074237752028440,10611356628042660),(0,1359848396685639),(2959990855089258,3229080932824645),(-5439393586742557,-4079545190056918),(4305441243766194,4574531321501581),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR05LL : Box := [(15917034942063990,16506554754733027),(137947636164554584,138831915883558139),(7074237752028440,10611356628042660),(0,1359848396685639),(2959990855089258,3229080932824645),(-5439393586742557,-4079545190056918),(4305441243766194,4574531321501581),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨34364313825059584,[7, 0, 9, 8, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨37693280212868352,[1, 4, 7, 0, 9, 8, 2]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit

def boxR05LR : Box := [(15917034942063990,16506554754733027),(138831915883558139,139716195602561694),(7074237752028440,10611356628042660),(0,1359848396685639),(2959990855089258,3229080932824645),(-5439393586742557,-4079545190056918),(4305441243766194,4574531321501581),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR05LRL : Box := [(15917034942063990,16506554754733027),(138831915883558139,139716195602561694),(7074237752028440,10611356628042660),(0,679924198342819),(2959990855089258,3229080932824645),(-5439393586742557,-4079545190056918),(4305441243766194,4574531321501581),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit

def boxR05LRR : Box := [(15917034942063990,16506554754733027),(138831915883558139,139716195602561694),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(2959990855089258,3229080932824645),(-5439393586742557,-4079545190056918),(4305441243766194,4574531321501581),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 3 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(15917034942063990,16506554754733027),(139716195602561694,141484755040568805),(7074237752028440,10611356628042660),(0,1359848396685639),(2959990855089258,3229080932824645),(-5439393586742557,-4079545190056918),(4305441243766194,4574531321501581),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR05RL : Box := [(15917034942063990,16506554754733027),(139716195602561694,140600475321565249),(7074237752028440,10611356628042660),(0,1359848396685639),(2959990855089258,3229080932824645),(-5439393586742557,-4079545190056918),(4305441243766194,4574531321501581),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR05RLL : Box := [(15917034942063990,16506554754733027),(139716195602561694,140600475321565249),(7074237752028440,10611356628042660),(0,679924198342819),(2959990855089258,3229080932824645),(-5439393586742557,-4079545190056918),(4305441243766194,4574531321501581),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit

def boxR05RLR : Box := [(15917034942063990,16506554754733027),(139716195602561694,140600475321565249),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(2959990855089258,3229080932824645),(-5439393586742557,-4079545190056918),(4305441243766194,4574531321501581),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 3 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(15917034942063990,16506554754733027),(140600475321565249,141484755040568805),(7074237752028440,10611356628042660),(0,1359848396685639),(2959990855089258,3229080932824645),(-5439393586742557,-4079545190056918),(4305441243766194,4574531321501581),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (334,285,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(0,1359848396685639),(3767261088295419,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 3, 1, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (334,309,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(8253277377366513,9432317002704587),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(0,1359848396685639),(3767261088295419,4305441243766194),(-1359848396685640,0),(4305441243766194,5381801554707742),(-1359848396685640,0),(0,2152720621883097)]

def boxR07L : Box := [(8253277377366513,9432317002704587),(134410517288540364,136179076726547474),(3537118876014220,7074237752028440),(0,1359848396685639),(3767261088295419,4305441243766194),(-1359848396685640,0),(4305441243766194,5381801554707742),(-1359848396685640,0),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨47119438846361600,[3, 1, 6, 4, 7, 0, 8]⟩,.terminal⟩,⟨⟨14759330516799488,[8, 1, 6, 4, 12, 0]⟩,.terminal⟩,⟨⟨10178824674766848,[0, 8, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(8253277377366513,9432317002704587),(136179076726547474,137947636164554584),(3537118876014220,7074237752028440),(0,1359848396685639),(3767261088295419,4305441243766194),(-1359848396685640,0),(4305441243766194,5381801554707742),(-1359848396685640,0),(0,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[3, 1, 6, 4, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (334,322,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(11790396253380733,14148475504056880),(137947636164554584,141484755040568805),(3537118876014220,7074237752028440),(679924198342819,1019886297514229),(3229080932824645,3831984660412168),(-4249526239642623,-4079545190056918),(4305441243766194,5381801554707742),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 10, 1, 4, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (334,352,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(16506554754733027,18864634005409174),(137947636164554584,141484755040568805),(0,7074237752028440),(0,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09L : Box := [(16506554754733027,17685594380071100),(137947636164554584,141484755040568805),(0,7074237752028440),(0,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09LL : Box := [(16506554754733027,17096074567402063),(137947636164554584,141484755040568805),(0,7074237752028440),(0,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09LLL : Box := [(16506554754733027,17096074567402063),(137947636164554584,141484755040568805),(0,7074237752028440),(0,2719696793371278),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit

def boxR09LLR : Box := [(16506554754733027,17096074567402063),(137947636164554584,141484755040568805),(0,7074237752028440),(0,2719696793371278),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 4 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(17096074567402063,17685594380071100),(137947636164554584,141484755040568805),(0,7074237752028440),(0,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 0 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(17685594380071100,18864634005409174),(137947636164554584,141484755040568805),(0,7074237752028440),(0,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (334,449,6,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(0,2719696793371278),(6458161865649291,8334980445144626),(-2719696793371279,0),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (334,465,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(134410517288540364,135294797007543919),(0,7074237752028440),(0,1359848396685639),(5381801554707742,5919981710178516),(-2719696793371279,0),(4752821624989775,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR11L : Box := [(0,4716158501352293),(134410517288540364,135294797007543919),(0,7074237752028440),(0,1359848396685639),(5381801554707742,5650891632443129),(-2719696793371279,0),(4752821624989775,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR11LL : Box := [(0,4716158501352293),(134410517288540364,134852657148042141),(0,7074237752028440),(0,1359848396685639),(5381801554707742,5650891632443129),(-2719696793371279,0),(4752821624989775,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR11LLL : Box := [(0,4716158501352293),(134410517288540364,134852657148042141),(0,7074237752028440),(0,679924198342819),(5381801554707742,5650891632443129),(-2719696793371279,0),(4752821624989775,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit

def boxR11LLR : Box := [(0,4716158501352293),(134410517288540364,134852657148042141),(0,7074237752028440),(679924198342819,1359848396685639),(5381801554707742,5650891632443129),(-2719696793371279,0),(4752821624989775,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR11LLRL : Box := [(0,4716158501352293),(134410517288540364,134852657148042141),(0,3537118876014220),(679924198342819,1359848396685639),(5381801554707742,5650891632443129),(-2719696793371279,0),(4752821624989775,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LLRL : EfficientHigh.check ruleR11LLRL boxR11LLRL = true := by decide +kernel

theorem areaR11LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLRL boxR11LLRL).symm.trans geometryR11LLRL) hit

def boxR11LLRR : Box := [(0,4716158501352293),(134410517288540364,134852657148042141),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(5381801554707742,5650891632443129),(-2719696793371279,0),(4752821624989775,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR11LLRRL : Box := [(0,2358079250676146),(134410517288540364,134852657148042141),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(5381801554707742,5650891632443129),(-2719696793371279,0),(4752821624989775,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11LLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LLRRL : EfficientHigh.check ruleR11LLRRL boxR11LLRRL = true := by decide +kernel

theorem areaR11LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLRRL boxR11LLRRL).symm.trans geometryR11LLRRL) hit

def boxR11LLRRR : Box := [(2358079250676146,4716158501352293),(134410517288540364,134852657148042141),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(5381801554707742,5650891632443129),(-2719696793371279,0),(4752821624989775,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11LLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR11LLRRR : EfficientHigh.check ruleR11LLRRR boxR11LLRRR = true := by decide +kernel

theorem areaR11LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLRRR boxR11LLRRR).symm.trans geometryR11LLRRR) hit

theorem areaR11LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LLRR 0 hit with left | right
  · exact areaR11LLRRL p w left
  · exact areaR11LLRRR p w right

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LLR 2 hit with left | right
  · exact areaR11LLRL p w left
  · exact areaR11LLRR p w right

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,4716158501352293),(134852657148042141,135294797007543919),(0,7074237752028440),(0,1359848396685639),(5381801554707742,5650891632443129),(-2719696793371279,0),(4752821624989775,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(134410517288540364,135294797007543919),(0,7074237752028440),(0,1359848396685639),(5650891632443129,5919981710178516),(-2719696793371279,0),(4752821624989775,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (334,523,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(137947636164554584,139716195602561694),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,4987205522844765),(-2719696793371279,0),(4542764370881990,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(137947636164554584,138831915883558139),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,4987205522844765),(-2719696793371279,0),(4542764370881990,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(9432317002704587,14148475504056880),(137947636164554584,138389776024056361),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,4987205522844765),(-2719696793371279,0),(4542764370881990,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12LLL : Box := [(9432317002704587,11790396253380733),(137947636164554584,138389776024056361),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,4987205522844765),(-2719696793371279,0),(4542764370881990,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit

def boxR12LLR : Box := [(11790396253380733,14148475504056880),(137947636164554584,138389776024056361),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,4987205522844765),(-2719696793371279,0),(4542764370881990,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12LLRL : Box := [(11790396253380733,14148475504056880),(137947636164554584,138389776024056361),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,4987205522844765),(-2719696793371279,-1359848396685640),(4542764370881990,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR12LLRL : EfficientHigh.check ruleR12LLRL boxR12LLRL = true := by decide +kernel

theorem areaR12LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLRL boxR12LLRL).symm.trans geometryR12LLRL) hit

def boxR12LLRR : Box := [(11790396253380733,14148475504056880),(137947636164554584,138389776024056361),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,4987205522844765),(-1359848396685640,0),(4542764370881990,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12LLRRL : Box := [(11790396253380733,14148475504056880),(137947636164554584,138389776024056361),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,4646323383305479),(-1359848396685640,0),(4542764370881990,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12LLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12LLRRL : EfficientHigh.check ruleR12LLRRL boxR12LLRRL = true := by decide +kernel

theorem areaR12LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLRRL boxR12LLRRL).symm.trans geometryR12LLRRL) hit

def boxR12LLRRR : Box := [(11790396253380733,14148475504056880),(137947636164554584,138389776024056361),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4646323383305479,4987205522844765),(-1359848396685640,0),(4542764370881990,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12LLRRR : FullHigh.Rule := .corner [⟨⟨39884805792046336,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14246463011133696,[0, 8, 2, 3, 1, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2675350415868672,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨7877053392845056,[0, 8, 2, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7373921426034176,[7, 0, 8, 2, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12LLRRR : EfficientHigh.check ruleR12LLRRR boxR12LLRRR = true := by decide +kernel

theorem areaR12LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLRRR boxR12LLRRR).symm.trans geometryR12LLRRR) hit

theorem areaR12LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLRR 4 hit with left | right
  · exact areaR12LLRRL p w left
  · exact areaR12LLRRR p w right

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLR 5 hit with left | right
  · exact areaR12LLRL p w left
  · exact areaR12LLRR p w right

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 0 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(9432317002704587,14148475504056880),(138389776024056361,138831915883558139),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,4987205522844765),(-2719696793371279,0),(4542764370881990,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4, 12]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,3) .done (.branch (2,1) (.branch (2,0) .done .done) .done)))

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,14148475504056880),(138831915883558139,139716195602561694),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,4987205522844765),(-2719696793371279,0),(4542764370881990,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨39884805792046336,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14246463011133696,[0, 8, 2, 3, 1, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2675350415868672,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨7877053392845056,[0, 8, 2, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7373921426034176,[7, 0, 8, 2, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (334,545,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(16506554754733027,17096074567402063),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(6996342021120065,7534522176590839),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR13L : Box := [(16506554754733027,17096074567402063),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(6996342021120065,7265432098855452),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR13LL : Box := [(16506554754733027,17096074567402063),(127336279536511924,130873398412526144),(0,3537118876014220),(0,2719696793371278),(6996342021120065,7265432098855452),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit

def boxR13LR : Box := [(16506554754733027,17096074567402063),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(0,2719696793371278),(6996342021120065,7265432098855452),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR13LRL : Box := [(16506554754733027,17096074567402063),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(0,2719696793371278),(6996342021120065,7265432098855452),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 1, 6, 4, 12]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit

def boxR13LRR : Box := [(16506554754733027,17096074567402063),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(0,2719696793371278),(6996342021120065,7265432098855452),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(16506554754733027,17096074567402063),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(7265432098855452,7534522176590839),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR13RL : Box := [(16506554754733027,17096074567402063),(127336279536511924,130873398412526144),(0,3537118876014220),(0,2719696793371278),(7265432098855452,7534522176590839),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(16506554754733027,17096074567402063),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(0,2719696793371278),(7265432098855452,7534522176590839),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR13RRL : Box := [(16506554754733027,17096074567402063),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(0,2719696793371278),(7265432098855452,7534522176590839),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit

def boxR13RRR : Box := [(16506554754733027,17096074567402063),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(0,2719696793371278),(7265432098855452,7534522176590839),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

def boxR13RRRL : Box := [(16506554754733027,17096074567402063),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(0,1359848396685639),(7265432098855452,7534522176590839),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

def boxR13RRRLL : Box := [(16506554754733027,17096074567402063),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(0,1359848396685639),(7265432098855452,7534522176590839),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-1359848396685640,0),(0,1076360310941548)]

def ruleR13RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RRRLL : EfficientHigh.check ruleR13RRRLL boxR13RRRLL = true := by decide +kernel

theorem areaR13RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLL boxR13RRRLL).symm.trans geometryR13RRRLL) hit

def boxR13RRRLR : Box := [(16506554754733027,17096074567402063),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(0,1359848396685639),(7265432098855452,7534522176590839),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR13RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13RRRLR : EfficientHigh.check ruleR13RRRLR boxR13RRRLR = true := by decide +kernel

theorem areaR13RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLR boxR13RRRLR).symm.trans geometryR13RRRLR) hit

theorem areaR13RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRL 8 hit with left | right
  · exact areaR13RRRLL p w left
  · exact areaR13RRRLR p w right

def boxR13RRRR : Box := [(16506554754733027,17096074567402063),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(7265432098855452,7534522176590839),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

def boxR13RRRRL : Box := [(16506554754733027,17096074567402063),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(7265432098855452,7534522176590839),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-1359848396685640,0),(0,1076360310941548)]

def ruleR13RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RRRRL : EfficientHigh.check ruleR13RRRRL boxR13RRRRL = true := by decide +kernel

theorem areaR13RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRL boxR13RRRRL).symm.trans geometryR13RRRRL) hit

def boxR13RRRRR : Box := [(16506554754733027,17096074567402063),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(7265432098855452,7534522176590839),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR13RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRRR : EfficientHigh.check ruleR13RRRRR boxR13RRRRR = true := by decide +kernel

theorem areaR13RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRR boxR13RRRRR).symm.trans geometryR13RRRRR) hit

theorem areaR13RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRR 8 hit with left | right
  · exact areaR13RRRRL p w left
  · exact areaR13RRRRR p w right

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRR 3 hit with left | right
  · exact areaR13RRRL p w left
  · exact areaR13RRRR p w right

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 7 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (334,558,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,6865904084968549),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨12274363646744832,[4, 7, 0, 8, 3, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨30999167593001728,[8, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨28784062798181376,[2, 3, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (334,593,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(5779355685913965,6119317785085375),(3498171010560032,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR15L : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(5779355685913965,6119317785085375),(3498171010560032,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR15LL : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(5779355685913965,5949336735499670),(3498171010560032,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR15LLL : Box := [(14148475504056880,15327515129394953),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(5779355685913965,5949336735499670),(3498171010560032,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨7027513122331904,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨14167811155075328,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨32214724623945728,[3, 1, 4, 7, 0, 9, 2]⟩,.terminal⟩,⟨⟨18647545136574976,[3, 1, 11, 4, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit

def boxR15LLR : Box := [(15327515129394953,16506554754733027),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(5779355685913965,5949336735499670),(3498171010560032,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨20183375702948608,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨3153191343322368,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨27395252407756800,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨21325774583900160,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 0 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(5949336735499670,6119317785085375),(3498171010560032,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨5052752911834112,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨54362350393483776,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨699103360215808,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨6643856434027008,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨5299530938367232,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 3 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(5779355685913965,6119317785085375),(3498171010560032,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (334,626,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0334B000
