import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12736635150198083,-12378143575827809),(-19037877553598949,-16318180760227671),(-16261239408267019,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-611578020757807)]

def boxR00L : Box := [(57772941641565597,58362461454234633),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12736635150198083,-12378143575827809),(-19037877553598949,-16318180760227671),(-16261239408267019,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-611578020757807)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12736635150198083,-12378143575827809),(-19037877553598949,-16318180760227671),(-16261239408267019,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-611578020757807)]

def boxR00RL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12736635150198083,-12378143575827809),(-19037877553598949,-16318180760227671),(-16261239408267019,-14588781569782801),(-5439393586742557,-2719696793371279),(-2152720621883098,-611578020757807)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 7, 1, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12736635150198083,-12378143575827809),(-19037877553598949,-16318180760227671),(-14588781569782801,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-611578020757807)]

def boxR00RRL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12736635150198083,-12378143575827809),(-19037877553598949,-16318180760227671),(-14588781569782801,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-611578020757807)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨15634636463032320,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨36849906412545280,[12, 0, 5, 2, 7, 1]⟩,.terminal⟩,⟨⟨19573051162350336,[1, 12, 0, 5, 6, 2]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit

def boxR00RRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12736635150198083,-12378143575827809),(-19037877553598949,-16318180760227671),(-14588781569782801,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-611578020757807)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 1, 8, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (768,14838,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10708440859451630),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01L : Box := [(56593902016227524,57772941641565597),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10708440859451630),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10708440859451630),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01RL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-16318180760227671,-10878787173485114),(-12916323731298583,-10708440859451630),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10708440859451630),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01RRL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-16318180760227671,-10878787173485114),(-12916323731298583,-10708440859451630),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit

def boxR01RRR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10708440859451630),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01RRRL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10708440859451630),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01RRRLL : Box := [(57772941641565597,58362461454234633),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10708440859451630),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RRRLL : EfficientHigh.check ruleR01RRRLL boxR01RRRLL = true := by decide +kernel

theorem areaR01RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLL boxR01RRRLL).symm.trans geometryR01RRRLL) hit

def boxR01RRRLR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10708440859451630),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01RRRLRL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10708440859451630),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01RRRLRLL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10708440859451630),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01RRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR01RRRLRLL : EfficientHigh.check ruleR01RRRLRLL boxR01RRRLRLL = true := by decide +kernel

theorem areaR01RRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRLL boxR01RRRLRLL).symm.trans geometryR01RRRLRLL) hit

def boxR01RRRLRLR : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10708440859451630),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01RRRLRLRL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10708440859451630),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01RRRLRLRLL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-16318180760227671,-14958332363542032),(-12916323731298583,-10708440859451630),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01RRRLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,0) .done (.branch (2,1) (.branch (0,0) (.branch (1,0) .done .done) .done) .done)) .done)

theorem geometryR01RRRLRLRLL : EfficientHigh.check ruleR01RRRLRLRLL boxR01RRRLRLRLL = true := by decide +kernel

theorem areaR01RRRLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRLRLL boxR01RRRLRLRLL).symm.trans geometryR01RRRLRLRLL) hit

def boxR01RRRLRLRLR : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-14958332363542032,-13598483966856393),(-12916323731298583,-10708440859451630),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01RRRLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLRLRLR : EfficientHigh.check ruleR01RRRLRLRLR boxR01RRRLRLRLR = true := by decide +kernel

theorem areaR01RRRLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRLRLR boxR01RRRLRLRLR).symm.trans geometryR01RRRLRLRLR) hit

theorem areaR01RRRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLRLRL 5 hit with left | right
  · exact areaR01RRRLRLRLL p w left
  · exact areaR01RRRLRLRLR p w right

def boxR01RRRLRLRR : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10708440859451630),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01RRRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLRLRR : EfficientHigh.check ruleR01RRRLRLRR boxR01RRRLRLRR = true := by decide +kernel

theorem areaR01RRRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRLRR boxR01RRRLRLRR).symm.trans geometryR01RRRLRLRR) hit

theorem areaR01RRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLRLR 3 hit with left | right
  · exact areaR01RRRLRLRL p w left
  · exact areaR01RRRLRLRR p w right

theorem areaR01RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLRL 2 hit with left | right
  · exact areaR01RRRLRLL p w left
  · exact areaR01RRRLRLR p w right

def boxR01RRRLRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10708440859451630),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01RRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLRR : EfficientHigh.check ruleR01RRRLRR boxR01RRRLRR = true := by decide +kernel

theorem areaR01RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRR boxR01RRRLRR).symm.trans geometryR01RRRLRR) hit

theorem areaR01RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLR 1 hit with left | right
  · exact areaR01RRRLRL p w left
  · exact areaR01RRRLRR p w right

theorem areaR01RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRL 0 hit with left | right
  · exact areaR01RRRLL p w left
  · exact areaR01RRRLR p w right

def boxR01RRRR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-10708440859451630),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRR : EfficientHigh.check ruleR01RRRR boxR01RRRR = true := by decide +kernel

theorem areaR01RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRR boxR01RRRR).symm.trans geometryR01RRRR) hit

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRR 5 hit with left | right
  · exact areaR01RRRL p w left
  · exact areaR01RRRR p w right

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 4 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 4 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (768,14838,16,0) = some boxR01 := by native_decide

def boxR02 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8836290170898073),(-11301783264886261,-10763603109415486),(-12947149970028009,-10878787173485114),(-14197298786270232,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (768,14855,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8632813936853772),(-11839963420357035,-11301783264886261),(-13156163109598184,-10878787173485114),(-14633977894203240,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-247298059858466)]

def boxR03L : Box := [(57772941641565597,58362461454234633),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8632813936853772),(-11839963420357035,-11301783264886261),(-13156163109598184,-10878787173485114),(-14633977894203240,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-247298059858466)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8632813936853772),(-11839963420357035,-11301783264886261),(-13156163109598184,-10878787173485114),(-14633977894203240,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-247298059858466)]

def boxR03RL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8632813936853772),(-11839963420357035,-11570873342621648),(-13156163109598184,-10878787173485114),(-14633977894203240,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-247298059858466)]

def boxR03RLL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,7074237752028440),(-10878787173485114,-8632813936853772),(-11839963420357035,-11570873342621648),(-13156163109598184,-10878787173485114),(-14633977894203240,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-247298059858466)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit

def boxR03RLR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,7074237752028440),(-10878787173485114,-8632813936853772),(-11839963420357035,-11570873342621648),(-13156163109598184,-10878787173485114),(-14633977894203240,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-247298059858466)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8632813936853772),(-11570873342621648,-11301783264886261),(-13156163109598184,-10878787173485114),(-14633977894203240,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-247298059858466)]

def boxR03RRL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,7074237752028440),(-10878787173485114,-8632813936853772),(-11570873342621648,-11301783264886261),(-13156163109598184,-10878787173485114),(-14633977894203240,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-247298059858466)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit

def boxR03RRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,7074237752028440),(-10878787173485114,-8632813936853772),(-11570873342621648,-11301783264886261),(-13156163109598184,-10878787173485114),(-14633977894203240,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-247298059858466)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 1 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (768,14855,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8552325604313406),(-12378143575827809,-11839963420357035),(-13238468734660186,-10878787173485114),(-15011101400663902,-13060265981148747),(-5439393586742557,-2719696793371279),(-2152720621883098,-711844001133763)]

def boxR04L : Box := [(57772941641565597,58362461454234633),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8552325604313406),(-12378143575827809,-11839963420357035),(-13238468734660186,-10878787173485114),(-15011101400663902,-13060265981148747),(-5439393586742557,-2719696793371279),(-2152720621883098,-711844001133763)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8552325604313406),(-12378143575827809,-11839963420357035),(-13238468734660186,-10878787173485114),(-15011101400663902,-13060265981148747),(-5439393586742557,-2719696793371279),(-2152720621883098,-711844001133763)]

def boxR04RL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8552325604313406),(-12378143575827809,-12109053498092422),(-13238468734660186,-10878787173485114),(-15011101400663902,-13060265981148747),(-5439393586742557,-2719696793371279),(-2152720621883098,-711844001133763)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 12]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8552325604313406),(-12109053498092422,-11839963420357035),(-13238468734660186,-10878787173485114),(-15011101400663902,-13060265981148747),(-5439393586742557,-2719696793371279),(-2152720621883098,-711844001133763)]

def boxR04RRL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,7074237752028440),(-10878787173485114,-8552325604313406),(-12109053498092422,-11839963420357035),(-13238468734660186,-10878787173485114),(-15011101400663902,-13060265981148747),(-5439393586742557,-2719696793371279),(-2152720621883098,-711844001133763)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit

def boxR04RRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,7074237752028440),(-10878787173485114,-8552325604313406),(-12109053498092422,-11839963420357035),(-13238468734660186,-10878787173485114),(-15011101400663902,-13060265981148747),(-5439393586742557,-2719696793371279),(-2152720621883098,-711844001133763)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 1 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (768,14855,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-14867976283930127,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05L : Box := [(57772941641565597,58362461454234633),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-14867976283930127,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-14867976283930127,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05RL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-14867976283930127,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-14867976283930127,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (768,14868,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-10878787173485114,-8159090380113836),(-15355018606064064,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06L : Box := [(57772941641565597,58362461454234633),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-10878787173485114,-8159090380113836),(-15355018606064064,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-10878787173485114,-8159090380113836),(-15355018606064064,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11570873342621648),(-10878787173485114,-8159090380113836),(-15355018606064064,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RLL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11570873342621648),(-10878787173485114,-8159090380113836),(-15355018606064064,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit

def boxR06RLR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11570873342621648),(-10878787173485114,-8159090380113836),(-15355018606064064,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RLRL : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-11839963420357035,-11570873342621648),(-10878787173485114,-8159090380113836),(-15355018606064064,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRL : EfficientHigh.check ruleR06RLRL boxR06RLRL = true := by decide +kernel

theorem areaR06RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRL boxR06RLRL).symm.trans geometryR06RLRL) hit

def boxR06RLRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11570873342621648),(-10878787173485114,-8159090380113836),(-15355018606064064,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,0) .done .done)) .done)

theorem geometryR06RLRR : EfficientHigh.check ruleR06RLRR boxR06RLRR = true := by decide +kernel

theorem areaR06RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRR boxR06RLRR).symm.trans geometryR06RLRR) hit

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLR 2 hit with left | right
  · exact areaR06RLRL p w left
  · exact areaR06RLRR p w right

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 1 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11570873342621648,-11301783264886261),(-10878787173485114,-8159090380113836),(-15355018606064064,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11570873342621648,-11301783264886261),(-10878787173485114,-8159090380113836),(-15355018606064064,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit

def boxR06RRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11570873342621648,-11301783264886261),(-10878787173485114,-8159090380113836),(-15355018606064064,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRRL : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-11570873342621648,-11301783264886261),(-10878787173485114,-8159090380113836),(-15355018606064064,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRL : EfficientHigh.check ruleR06RRRL boxR06RRRL = true := by decide +kernel

theorem areaR06RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRL boxR06RRRL).symm.trans geometryR06RRRL) hit

def boxR06RRRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-11570873342621648,-11301783264886261),(-10878787173485114,-8159090380113836),(-15355018606064064,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRRRL : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11570873342621648,-11301783264886261),(-10878787173485114,-8159090380113836),(-15355018606064064,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRRRLL : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11570873342621648,-11301783264886261),(-10878787173485114,-9518938776799475),(-15355018606064064,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRRRLLL : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11570873342621648,-11301783264886261),(-10878787173485114,-9518938776799475),(-15355018606064064,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR06RRRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRRLLL : EfficientHigh.check ruleR06RRRRLLL boxR06RRRRLLL = true := by decide +kernel

theorem areaR06RRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRLLL boxR06RRRRLLL).symm.trans geometryR06RRRRLLL) hit

def boxR06RRRRLLR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11570873342621648,-11301783264886261),(-10878787173485114,-9518938776799475),(-15355018606064064,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR06RRRRLLRL : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11570873342621648,-11301783264886261),(-10878787173485114,-9518938776799475),(-15355018606064064,-14135671168681324),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRRRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06RRRRLLRL : EfficientHigh.check ruleR06RRRRLLRL boxR06RRRRLLRL = true := by decide +kernel

theorem areaR06RRRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRLLRL boxR06RRRRLLRL).symm.trans geometryR06RRRRLLRL) hit

def boxR06RRRRLLRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11570873342621648,-11301783264886261),(-10878787173485114,-9518938776799475),(-14135671168681324,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRRRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR06RRRRLLRR : EfficientHigh.check ruleR06RRRRLLRR boxR06RRRRLLRR = true := by decide +kernel

theorem areaR06RRRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRLLRR boxR06RRRRLLRR).symm.trans geometryR06RRRRLLRR) hit

theorem areaR06RRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRLLR 6 hit with left | right
  · exact areaR06RRRRLLRL p w left
  · exact areaR06RRRRLLRR p w right

theorem areaR06RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRLL 7 hit with left | right
  · exact areaR06RRRRLLL p w left
  · exact areaR06RRRRLLR p w right

def boxR06RRRRLR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11570873342621648,-11301783264886261),(-9518938776799475,-8159090380113836),(-15355018606064064,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06RRRRLR : EfficientHigh.check ruleR06RRRRLR boxR06RRRRLR = true := by decide +kernel

theorem areaR06RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRLR boxR06RRRRLR).symm.trans geometryR06RRRRLR) hit

theorem areaR06RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRL 5 hit with left | right
  · exact areaR06RRRRLL p w left
  · exact areaR06RRRRLR p w right

def boxR06RRRRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-11570873342621648,-11301783264886261),(-10878787173485114,-8159090380113836),(-15355018606064064,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done .done) .done)

theorem geometryR06RRRRR : EfficientHigh.check ruleR06RRRRR boxR06RRRRR = true := by decide +kernel

theorem areaR06RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRR boxR06RRRRR).symm.trans geometryR06RRRRR) hit

theorem areaR06RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRR 3 hit with left | right
  · exact areaR06RRRRL p w left
  · exact areaR06RRRRR p w right

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRR 2 hit with left | right
  · exact areaR06RRRL p w left
  · exact areaR06RRRR p w right

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (768,14868,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(60131020892241743,61310060517579817),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-4419507289228328,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR07L : Box := [(60131020892241743,61310060517579817),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-4419507289228328,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR07LL : Box := [(60131020892241743,60720540704910780),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-4419507289228328,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit

def boxR07LR : Box := [(60720540704910780,61310060517579817),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-4419507289228328,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR07LRL : Box := [(60720540704910780,61310060517579817),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-4419507289228328,-4079545190056918),(-2152720621883098,-1614540466412324)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit

def boxR07LRR : Box := [(60720540704910780,61310060517579817),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-4419507289228328,-4079545190056918),(-1614540466412324,-1076360310941549)]

def boxR07LRRL : Box := [(60720540704910780,61310060517579817),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-4419507289228328,-4079545190056918),(-1614540466412324,-1076360310941549)]

def ruleR07LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07LRRL : EfficientHigh.check ruleR07LRRL boxR07LRRL = true := by decide +kernel

theorem areaR07LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRRL boxR07LRRL).symm.trans geometryR07LRRL) hit

def boxR07LRRR : Box := [(60720540704910780,61310060517579817),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4419507289228328,-4079545190056918),(-1614540466412324,-1076360310941549)]

def boxR07LRRRL : Box := [(60720540704910780,61310060517579817),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4419507289228328,-4249526239642623),(-1614540466412324,-1076360310941549)]

def ruleR07LRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR07LRRRL : EfficientHigh.check ruleR07LRRRL boxR07LRRRL = true := by decide +kernel

theorem areaR07LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRRRL boxR07LRRRL).symm.trans geometryR07LRRRL) hit

def boxR07LRRRR : Box := [(60720540704910780,61310060517579817),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4249526239642623,-4079545190056918),(-1614540466412324,-1076360310941549)]

def boxR07LRRRRL : Box := [(60720540704910780,61310060517579817),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4249526239642623,-4079545190056918),(-1614540466412324,-1076360310941549)]

def boxR07LRRRRLL : Box := [(60720540704910780,61310060517579817),(343100530973379353,346637649849393573),(3537118876014220,4421398595017775),(-16318180760227671,-15638256561884852),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4249526239642623,-4079545190056918),(-1614540466412324,-1076360310941549)]

def boxR07LRRRRLLL : Box := [(60720540704910780,61310060517579817),(343100530973379353,346637649849393573),(3537118876014220,4421398595017775),(-16318180760227671,-15638256561884852),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4249526239642623,-4079545190056918),(-1614540466412324,-1076360310941549)]

def ruleR07LRRRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR07LRRRRLLL : EfficientHigh.check ruleR07LRRRRLLL boxR07LRRRRLLL = true := by decide +kernel

theorem areaR07LRRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRRRRLLL boxR07LRRRRLLL).symm.trans geometryR07LRRRRLLL) hit

def boxR07LRRRRLLR : Box := [(60720540704910780,61310060517579817),(343100530973379353,346637649849393573),(3537118876014220,4421398595017775),(-16318180760227671,-15638256561884852),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4249526239642623,-4079545190056918),(-1614540466412324,-1076360310941549)]

def ruleR07LRRRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LRRRRLLR : EfficientHigh.check ruleR07LRRRRLLR boxR07LRRRRLLR = true := by decide +kernel

theorem areaR07LRRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRRRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRRRRLLR boxR07LRRRRLLR).symm.trans geometryR07LRRRRLLR) hit

theorem areaR07LRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRRRRLL 6 hit with left | right
  · exact areaR07LRRRRLLL p w left
  · exact areaR07LRRRRLLR p w right

def boxR07LRRRRLR : Box := [(60720540704910780,61310060517579817),(343100530973379353,346637649849393573),(4421398595017775,5305678314021330),(-16318180760227671,-15638256561884852),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4249526239642623,-4079545190056918),(-1614540466412324,-1076360310941549)]

def ruleR07LRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR07LRRRRLR : EfficientHigh.check ruleR07LRRRRLR boxR07LRRRRLR = true := by decide +kernel

theorem areaR07LRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRRRRLR boxR07LRRRRLR).symm.trans geometryR07LRRRRLR) hit

theorem areaR07LRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRRRRL 2 hit with left | right
  · exact areaR07LRRRRLL p w left
  · exact areaR07LRRRRLR p w right

def boxR07LRRRRR : Box := [(60720540704910780,61310060517579817),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-15638256561884852,-14958332363542032),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4249526239642623,-4079545190056918),(-1614540466412324,-1076360310941549)]

def ruleR07LRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR07LRRRRR : EfficientHigh.check ruleR07LRRRRR boxR07LRRRRR = true := by decide +kernel

theorem areaR07LRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRRRRR boxR07LRRRRR).symm.trans geometryR07LRRRRR) hit

theorem areaR07LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRRRR 3 hit with left | right
  · exact areaR07LRRRRL p w left
  · exact areaR07LRRRRR p w right

theorem areaR07LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRRR 7 hit with left | right
  · exact areaR07LRRRL p w left
  · exact areaR07LRRRR p w right

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRR 5 hit with left | right
  · exact areaR07LRRL p w left
  · exact areaR07LRRR p w right

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 8 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 0 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(60131020892241743,61310060517579817),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-4419507289228328,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (768,14883,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-8610882487532389,-5367217097674466),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08L : Box := [(56593902016227524,57772941641565597),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-8610882487532389,-5367217097674466),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-8610882487532389,-5367217097674466),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-21757574346970227,-16318180760227671),(-8610882487532389,-5367217097674466),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-21757574346970227,-16318180760227671),(-8610882487532389,-5367217097674466),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-21757574346970227,-16318180760227671),(-8610882487532389,-5367217097674466),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRLL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-21757574346970227,-19037877553598949),(-8610882487532389,-5367217097674466),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RRLL : EfficientHigh.check ruleR08RRLL boxR08RRLL = true := by decide +kernel

theorem areaR08RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLL boxR08RRLL).symm.trans geometryR08RRLL) hit

def boxR08RRLR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-19037877553598949,-16318180760227671),(-8610882487532389,-5367217097674466),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRLRL : Box := [(57772941641565597,58362461454234633),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-19037877553598949,-16318180760227671),(-8610882487532389,-5367217097674466),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RRLRL : EfficientHigh.check ruleR08RRLRL boxR08RRLRL = true := by decide +kernel

theorem areaR08RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLRL boxR08RRLRL).symm.trans geometryR08RRLRL) hit

def boxR08RRLRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-19037877553598949,-16318180760227671),(-8610882487532389,-5367217097674466),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRLRRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9418152720738551),(-19037877553598949,-16318180760227671),(-8610882487532389,-5367217097674466),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRLRRLL : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9418152720738551),(-19037877553598949,-16318180760227671),(-8610882487532389,-6989049792603428),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLRRLL : EfficientHigh.check ruleR08RRLRRLL boxR08RRLRRLL = true := by decide +kernel

theorem areaR08RRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLRRLL boxR08RRLRRLL).symm.trans geometryR08RRLRRLL) hit

def boxR08RRLRRLR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9418152720738551),(-19037877553598949,-16318180760227671),(-6989049792603428,-5367217097674466),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR08RRLRRLR : EfficientHigh.check ruleR08RRLRRLR boxR08RRLRRLR = true := by decide +kernel

theorem areaR08RRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLRRLR boxR08RRLRRLR).symm.trans geometryR08RRLRRLR) hit

theorem areaR08RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLRRL 6 hit with left | right
  · exact areaR08RRLRRLL p w left
  · exact areaR08RRLRRLR p w right

def boxR08RRLRRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9418152720738551,-9149062643003164),(-19037877553598949,-16318180760227671),(-8610882487532389,-5367217097674466),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRLRRRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9418152720738551,-9149062643003164),(-19037877553598949,-16318180760227671),(-8610882487532389,-6989049792603428),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR08RRLRRRL : EfficientHigh.check ruleR08RRLRRRL boxR08RRLRRRL = true := by decide +kernel

theorem areaR08RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLRRRL boxR08RRLRRRL).symm.trans geometryR08RRLRRRL) hit

def boxR08RRLRRRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9418152720738551,-9149062643003164),(-19037877553598949,-16318180760227671),(-6989049792603428,-5367217097674466),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR08RRLRRRR : EfficientHigh.check ruleR08RRLRRRR boxR08RRLRRRR = true := by decide +kernel

theorem areaR08RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLRRRR boxR08RRLRRRR).symm.trans geometryR08RRLRRRR) hit

theorem areaR08RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLRRR 6 hit with left | right
  · exact areaR08RRLRRRL p w left
  · exact areaR08RRLRRRR p w right

theorem areaR08RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLRR 4 hit with left | right
  · exact areaR08RRLRRL p w left
  · exact areaR08RRLRRR p w right

theorem areaR08RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLR 0 hit with left | right
  · exact areaR08RRLRL p w left
  · exact areaR08RRLRR p w right

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRL 5 hit with left | right
  · exact areaR08RRLL p w left
  · exact areaR08RRLR p w right

def boxR08RRR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-21757574346970227,-16318180760227671),(-8610882487532389,-5367217097674466),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRRL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-21757574346970227,-19037877553598949),(-8610882487532389,-5367217097674466),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RRRL : EfficientHigh.check ruleR08RRRL boxR08RRRL = true := by decide +kernel

theorem areaR08RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRL boxR08RRRL).symm.trans geometryR08RRRL) hit

def boxR08RRRR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-5367217097674466),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRRRL : Box := [(57772941641565597,58362461454234633),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-5367217097674466),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RRRRL : EfficientHigh.check ruleR08RRRRL boxR08RRRRL = true := by decide +kernel

theorem areaR08RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRL boxR08RRRRL).symm.trans geometryR08RRRRL) hit

def boxR08RRRRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-5367217097674466),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRRRRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-6989049792603428),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRRRRLL : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-6989049792603428),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRRRRLLL : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-6989049792603428),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRRRRLLLL : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-9149062643003164,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-6989049792603428),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRRRRLLLLL : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-9149062643003164,-8610882487532389),(-19037877553598949,-17678029156913310),(-8610882487532389,-6989049792603428),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRRRRLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RRRRRLLLLL : EfficientHigh.check ruleR08RRRRRLLLLL boxR08RRRRRLLLLL = true := by decide +kernel

theorem areaR08RRRRRLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRRLLLLL boxR08RRRRRLLLLL).symm.trans geometryR08RRRRRLLLLL) hit

def boxR08RRRRRLLLLR : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-9149062643003164,-8610882487532389),(-17678029156913310,-16318180760227671),(-8610882487532389,-6989049792603428),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRRRRLLLLRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-9149062643003164,-8610882487532389),(-17678029156913310,-16318180760227671),(-8610882487532389,-6989049792603428),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR08RRRRRLLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 4, 0]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRRRLLLLRL : EfficientHigh.check ruleR08RRRRRLLLLRL boxR08RRRRRLLLLRL = true := by decide +kernel

theorem areaR08RRRRRLLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRLLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRRLLLLRL boxR08RRRRRLLLLRL).symm.trans geometryR08RRRRRLLLLRL) hit

def boxR08RRRRRLLLLRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-9149062643003164,-8610882487532389),(-17678029156913310,-16318180760227671),(-8610882487532389,-6989049792603428),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRRRRLLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRRRLLLLRR : EfficientHigh.check ruleR08RRRRRLLLLRR boxR08RRRRRLLLLRR = true := by decide +kernel

theorem areaR08RRRRRLLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRLLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRRLLLLRR boxR08RRRRRLLLLRR).symm.trans geometryR08RRRRRLLLLRR) hit

theorem areaR08RRRRRLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRLLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRRLLLLR 7 hit with left | right
  · exact areaR08RRRRRLLLLRL p w left
  · exact areaR08RRRRRLLLLRR p w right

theorem areaR08RRRRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRRLLLL 5 hit with left | right
  · exact areaR08RRRRRLLLLL p w left
  · exact areaR08RRRRRLLLLR p w right

def boxR08RRRRRLLLR : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-9149062643003164,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-6989049792603428),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRRRRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RRRRRLLLR : EfficientHigh.check ruleR08RRRRRLLLR boxR08RRRRRLLLR = true := by decide +kernel

theorem areaR08RRRRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRRLLLR boxR08RRRRRLLLR).symm.trans geometryR08RRRRRLLLR) hit

theorem areaR08RRRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRRLLL 3 hit with left | right
  · exact areaR08RRRRRLLLL p w left
  · exact areaR08RRRRRLLLR p w right

def boxR08RRRRRLLR : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-6989049792603428),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRRRRLLRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-9149062643003164,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-6989049792603428),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRRRRLLRLL : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-9149062643003164,-8610882487532389),(-19037877553598949,-17678029156913310),(-8610882487532389,-6989049792603428),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRRRRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RRRRRLLRLL : EfficientHigh.check ruleR08RRRRRLLRLL boxR08RRRRRLLRLL = true := by decide +kernel

theorem areaR08RRRRRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRRLLRLL boxR08RRRRRLLRLL).symm.trans geometryR08RRRRRLLRLL) hit

def boxR08RRRRRLLRLR : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-9149062643003164,-8610882487532389),(-17678029156913310,-16318180760227671),(-8610882487532389,-6989049792603428),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRRRRLLRLRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-9149062643003164,-8610882487532389),(-17678029156913310,-16318180760227671),(-8610882487532389,-6989049792603428),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR08RRRRRLLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08RRRRRLLRLRL : EfficientHigh.check ruleR08RRRRRLLRLRL boxR08RRRRRLLRLRL = true := by decide +kernel

theorem areaR08RRRRRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRRLLRLRL boxR08RRRRRLLRLRL).symm.trans geometryR08RRRRRLLRLRL) hit

def boxR08RRRRRLLRLRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-9149062643003164,-8610882487532389),(-17678029156913310,-16318180760227671),(-8610882487532389,-6989049792603428),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR08RRRRRLLRLRRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-9149062643003164,-8610882487532389),(-17678029156913310,-16318180760227671),(-8610882487532389,-6989049792603428),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR08RRRRRLLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRRRLLRLRRL : EfficientHigh.check ruleR08RRRRRLLRLRRL boxR08RRRRRLLRLRRL = true := by decide +kernel

theorem areaR08RRRRRLLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRLLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRRLLRLRRL boxR08RRRRRLLRLRRL).symm.trans geometryR08RRRRRLLRLRRL) hit

def boxR08RRRRRLLRLRRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-9149062643003164,-8610882487532389),(-17678029156913310,-16318180760227671),(-8610882487532389,-6989049792603428),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR08RRRRRLLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRRRLLRLRRR : EfficientHigh.check ruleR08RRRRRLLRLRRR boxR08RRRRRLLRLRRR = true := by decide +kernel

theorem areaR08RRRRRLLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRLLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRRLLRLRRR boxR08RRRRRLLRLRRR).symm.trans geometryR08RRRRRLLRLRRR) hit

theorem areaR08RRRRRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRLLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRRLLRLRR 8 hit with left | right
  · exact areaR08RRRRRLLRLRRL p w left
  · exact areaR08RRRRRLLRLRRR p w right

theorem areaR08RRRRRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRRLLRLR 7 hit with left | right
  · exact areaR08RRRRRLLRLRL p w left
  · exact areaR08RRRRRLLRLRR p w right

theorem areaR08RRRRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRRLLRL 5 hit with left | right
  · exact areaR08RRRRRLLRLL p w left
  · exact areaR08RRRRRLLRLR p w right

def boxR08RRRRRLLRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-9149062643003164,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-6989049792603428),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRRRRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RRRRRLLRR : EfficientHigh.check ruleR08RRRRRLLRR boxR08RRRRRLLRR = true := by decide +kernel

theorem areaR08RRRRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRRLLRR boxR08RRRRRLLRR).symm.trans geometryR08RRRRRLLRR) hit

theorem areaR08RRRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRRLLR 3 hit with left | right
  · exact areaR08RRRRRLLRL p w left
  · exact areaR08RRRRRLLRR p w right

theorem areaR08RRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRRLL 2 hit with left | right
  · exact areaR08RRRRRLLL p w left
  · exact areaR08RRRRRLLR p w right

def boxR08RRRRRLR : Box := [(58362461454234633,58951981266903670),(350174768725407793,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-6989049792603428),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR08RRRRRLR : EfficientHigh.check ruleR08RRRRRLR boxR08RRRRRLR = true := by decide +kernel

theorem areaR08RRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRRLR boxR08RRRRRLR).symm.trans geometryR08RRRRRLR) hit

theorem areaR08RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRRL 1 hit with left | right
  · exact areaR08RRRRRLL p w left
  · exact areaR08RRRRRLR p w right

def boxR08RRRRRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-19037877553598949,-16318180760227671),(-6989049792603428,-5367217097674466),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR08RRRRRR : EfficientHigh.check ruleR08RRRRRR boxR08RRRRRR = true := by decide +kernel

theorem areaR08RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRRR boxR08RRRRRR).symm.trans geometryR08RRRRRR) hit

theorem areaR08RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRR 6 hit with left | right
  · exact areaR08RRRRRL p w left
  · exact areaR08RRRRRR p w right

theorem areaR08RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRR 0 hit with left | right
  · exact areaR08RRRRL p w left
  · exact areaR08RRRRR p w right

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRR 5 hit with left | right
  · exact areaR08RRRL p w left
  · exact areaR08RRRR p w right

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 4 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 4 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (768,14901,6,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10696975055088316,-8610882487532389),(-21757574346970227,-16318180760227671),(-8610882487532389,-6033245439367034),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (768,14901,12,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9687242798473938,-9418152720738551),(-10878787173485114,-8159090380113836),(-8610882487532389,-6525867901583268),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR10L : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-9687242798473938,-9418152720738551),(-10878787173485114,-8159090380113836),(-8610882487532389,-6525867901583268),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-9687242798473938,-9418152720738551),(-10878787173485114,-8159090380113836),(-8610882487532389,-6525867901583268),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (768,14925,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-10878787173485114,-8159090380113836),(-8610882487532389,-6756148119457798),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (768,14925,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-8610882487532389,-5260939352227926),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR12L : Box := [(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-8610882487532389,-5260939352227926),(-5439393586742557,-4759469388399738),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-8610882487532389,-5260939352227926),(-4759469388399738,-4079545190056918),(-2152720621883098,0)]

def boxR12RL : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-8610882487532389,-5260939352227926),(-4759469388399738,-4079545190056918),(-2152720621883098,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-8610882487532389,-5260939352227926),(-4759469388399738,-4079545190056918),(-2152720621883098,0)]

def boxR12RRL : Box := [(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-8610882487532389,-5260939352227926),(-4759469388399738,-4419507289228328),(-2152720621883098,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit

def boxR12RRR : Box := [(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-8610882487532389,-5260939352227926),(-4419507289228328,-4079545190056918),(-2152720621883098,0)]

def boxR12RRRL : Box := [(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-8610882487532389,-6935910919880158),(-4419507289228328,-4079545190056918),(-2152720621883098,0)]

def ruleR12RRRL : FullHigh.Rule := .corner [⟨⟨64304297387256576,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨7753296650671360,[12, 0, 9, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR12RRRL : EfficientHigh.check ruleR12RRRL boxR12RRRL = true := by decide +kernel

theorem areaR12RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRL boxR12RRRL).symm.trans geometryR12RRRL) hit

def boxR12RRRR : Box := [(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-6935910919880158,-5260939352227926),(-4419507289228328,-4079545190056918),(-2152720621883098,0)]

def ruleR12RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RRRR : EfficientHigh.check ruleR12RRRR boxR12RRRR = true := by decide +kernel

theorem areaR12RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRR boxR12RRRR).symm.trans geometryR12RRRR) hit

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRR 6 hit with left | right
  · exact areaR12RRRL p w left
  · exact areaR12RRRR p w right

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 0 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (768,14949,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-5507518997873834),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 12, 0]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (768,14962,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-14837126986770609,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (768,15018,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-10878787173485114,-8187951968541816),(-10225422953944712,-9687242798473938),(-13579088584557173,-10878787173485114),(-14961222413494907,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (768,15025,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0768B004
