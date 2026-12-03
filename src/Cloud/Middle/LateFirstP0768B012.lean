import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12837963980086098,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-10702305875895241),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (768,23213,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01L : Box := [(56593902016227524,57772941641565597),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-16318180760227671,-10878787173485114),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-16318180760227671,-10878787173485114),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRLL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-16318180760227671,-13598483966856393),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRLLL : Box := [(57772941641565597,58362461454234633),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-16318180760227671,-13598483966856393),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RRLLL : EfficientHigh.check ruleR01RRLLL boxR01RRLLL = true := by decide +kernel

theorem areaR01RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLL boxR01RRLLL).symm.trans geometryR01RRLLL) hit

def boxR01RRLLR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-16318180760227671,-13598483966856393),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRLLRL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-11570873342621648),(-16318180760227671,-13598483966856393),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR01RRLLRL : EfficientHigh.check ruleR01RRLLRL boxR01RRLLRL = true := by decide +kernel

theorem areaR01RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLRL boxR01RRLLRL).symm.trans geometryR01RRLLRL) hit

def boxR01RRLLRR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11570873342621648,-11301783264886261),(-16318180760227671,-13598483966856393),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRLLRRL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11570873342621648,-11301783264886261),(-16318180760227671,-13598483966856393),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRLLRRLL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-11570873342621648,-11301783264886261),(-16318180760227671,-13598483966856393),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RRLLRRLL : EfficientHigh.check ruleR01RRLLRRLL boxR01RRLLRRLL = true := by decide +kernel

theorem areaR01RRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLRRLL boxR01RRLLRRLL).symm.trans geometryR01RRLLRRLL) hit

def boxR01RRLLRRLR : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-11570873342621648,-11301783264886261),(-16318180760227671,-13598483966856393),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)

theorem geometryR01RRLLRRLR : EfficientHigh.check ruleR01RRLLRRLR boxR01RRLLRRLR = true := by decide +kernel

theorem areaR01RRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLRRLR boxR01RRLLRRLR).symm.trans geometryR01RRLLRRLR) hit

theorem areaR01RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLLRRL 2 hit with left | right
  · exact areaR01RRLLRRLL p w left
  · exact areaR01RRLLRRLR p w right

def boxR01RRLLRRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11570873342621648,-11301783264886261),(-16318180760227671,-13598483966856393),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR01RRLLRRR : EfficientHigh.check ruleR01RRLLRRR boxR01RRLLRRR = true := by decide +kernel

theorem areaR01RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLRRR boxR01RRLLRRR).symm.trans geometryR01RRLLRRR) hit

theorem areaR01RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLLRR 1 hit with left | right
  · exact areaR01RRLLRRL p w left
  · exact areaR01RRLLRRR p w right

theorem areaR01RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLLR 4 hit with left | right
  · exact areaR01RRLLRL p w left
  · exact areaR01RRLLRR p w right

theorem areaR01RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLL 0 hit with left | right
  · exact areaR01RRLLL p w left
  · exact areaR01RRLLR p w right

def boxR01RRLR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-13598483966856393,-10878787173485114),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR01RRLR : EfficientHigh.check ruleR01RRLR boxR01RRLR = true := by decide +kernel

theorem areaR01RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLR boxR01RRLR).symm.trans geometryR01RRLR) hit

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRL 5 hit with left | right
  · exact areaR01RRLL p w left
  · exact areaR01RRLR p w right

def boxR01RRR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRRL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRRLL : Box := [(57772941641565597,58362461454234633),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RRRLL : EfficientHigh.check ruleR01RRRLL boxR01RRRLL = true := by decide +kernel

theorem areaR01RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLL boxR01RRRLL).symm.trans geometryR01RRRLL) hit

def boxR01RRRLR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRRLRL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRRLRLL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLRLL : EfficientHigh.check ruleR01RRRLRLL boxR01RRRLRLL = true := by decide +kernel

theorem areaR01RRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRLL boxR01RRRLRLL).symm.trans geometryR01RRRLRLL) hit

def boxR01RRRLRLR : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR01RRRLRLR : EfficientHigh.check ruleR01RRRLRLR boxR01RRRLRLR = true := by decide +kernel

theorem areaR01RRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRLR boxR01RRRLRLR).symm.trans geometryR01RRRLRLR) hit

theorem areaR01RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLRL 2 hit with left | right
  · exact areaR01RRRLRLL p w left
  · exact areaR01RRRLRLR p w right

def boxR01RRRLRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRRLRRL : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLRRL : EfficientHigh.check ruleR01RRRLRRL boxR01RRRLRRL = true := by decide +kernel

theorem areaR01RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRRL boxR01RRRLRRL).symm.trans geometryR01RRRLRRL) hit

def boxR01RRRLRRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR01RRRLRRR : EfficientHigh.check ruleR01RRRLRRR boxR01RRRLRRR = true := by decide +kernel

theorem areaR01RRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRRR boxR01RRRLRRR).symm.trans geometryR01RRRLRRR) hit

theorem areaR01RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLRR 2 hit with left | right
  · exact areaR01RRRLRRL p w left
  · exact areaR01RRRLRRR p w right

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

def boxR01RRRR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩] .done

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

theorem source_R01 : stationaryView.lookup (768,23213,14,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02L : Box := [(56593902016227524,57772941641565597),(382008838609535774,389083076361564214),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RL : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RLL : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-12378143575827809),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit

def boxR02RLR : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12378143575827809,-11839963420357035),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RLRL : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12378143575827809,-11839963420357035),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR02RLRL : EfficientHigh.check ruleR02RLRL boxR02RLRL = true := by decide +kernel

theorem areaR02RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRL boxR02RLRL).symm.trans geometryR02RLRL) hit

def boxR02RLRR : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12378143575827809,-11839963420357035),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02RLRR : EfficientHigh.check ruleR02RLRR boxR02RLRR = true := by decide +kernel

theorem areaR02RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRR boxR02RLRR).symm.trans geometryR02RLRR) hit

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLR 5 hit with left | right
  · exact areaR02RLRL p w left
  · exact areaR02RLRR p w right

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 4 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RRL : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RRLL : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RRLLL : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-16318180760227671,-13598483966856393),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02RRLLL : EfficientHigh.check ruleR02RRLLL boxR02RRLLL = true := by decide +kernel

theorem areaR02RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLLL boxR02RRLLL).symm.trans geometryR02RRLLL) hit

def boxR02RRLLR : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR02RRLLR : EfficientHigh.check ruleR02RRLLR boxR02RRLLR = true := by decide +kernel

theorem areaR02RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLLR boxR02RRLLR).symm.trans geometryR02RRLLR) hit

theorem areaR02RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRLL 6 hit with left | right
  · exact areaR02RRLLL p w left
  · exact areaR02RRLLR p w right

def boxR02RRLR : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02RRLR : EfficientHigh.check ruleR02RRLR boxR02RRLR = true := by decide +kernel

theorem areaR02RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLR boxR02RRLR).symm.trans geometryR02RRLR) hit

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRL 5 hit with left | right
  · exact areaR02RRLL p w left
  · exact areaR02RRLR p w right

def boxR02RRR : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RRRL : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RRRLL : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRLL : EfficientHigh.check ruleR02RRRLL boxR02RRRLL = true := by decide +kernel

theorem areaR02RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLL boxR02RRRLL).symm.trans geometryR02RRRLL) hit

def boxR02RRRLR : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RRRLR : FullHigh.Rule := .corner [⟨⟨22324785221023232,[5, 2, 10, 1, 8, 12, 0]⟩,.terminal⟩,⟨⟨28318992868712704,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨21413815948192000,[5, 2, 1, 8, 12, 0]⟩,.terminal⟩] .done

theorem geometryR02RRRLR : EfficientHigh.check ruleR02RRRLR boxR02RRRLR = true := by decide +kernel

theorem areaR02RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLR boxR02RRRLR).symm.trans geometryR02RRRLR) hit

theorem areaR02RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRL 6 hit with left | right
  · exact areaR02RRRLL p w left
  · exact areaR02RRRLR p w right

def boxR02RRRR : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02RRRR : EfficientHigh.check ruleR02RRRR boxR02RRRR = true := by decide +kernel

theorem areaR02RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRR boxR02RRRR).symm.trans geometryR02RRRR) hit

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRR 5 hit with left | right
  · exact areaR02RRRL p w left
  · exact areaR02RRRR p w right

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 4 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 4 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (768,23213,16,0) = some boxR02 := by native_decide

def boxR03 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8674540327833315),(-11301783264886261,-10763603109415486),(-13110554255451877,-10878787173485114),(-14331413100869564,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03L : Box := [(57772941641565597,58362461454234633),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8674540327833315),(-11301783264886261,-10763603109415486),(-13110554255451877,-10878787173485114),(-14331413100869564,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8674540327833315),(-11301783264886261,-10763603109415486),(-13110554255451877,-10878787173485114),(-14331413100869564,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,7074237752028440),(-10878787173485114,-8674540327833315),(-11301783264886261,-10763603109415486),(-13110554255451877,-10878787173485114),(-14331413100869564,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RLL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,3537118876014220),(-10878787173485114,-8674540327833315),(-11301783264886261,-10763603109415486),(-13110554255451877,-10878787173485114),(-14331413100869564,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit

def boxR03RLR : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(3537118876014220,7074237752028440),(-10878787173485114,-8674540327833315),(-11301783264886261,-10763603109415486),(-13110554255451877,-10878787173485114),(-14331413100869564,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,7074237752028440),(-10878787173485114,-8674540327833315),(-11301783264886261,-10763603109415486),(-13110554255451877,-10878787173485114),(-14331413100869564,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (768,23227,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8393886087118751),(-11839963420357035,-11301783264886261),(-13392941481303054,-10878787173485114),(-14831055413896973,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-158055450218433)]

def boxR04L : Box := [(57772941641565597,58362461454234633),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8393886087118751),(-11839963420357035,-11301783264886261),(-13392941481303054,-10878787173485114),(-14831055413896973,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-158055450218433)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8393886087118751),(-11839963420357035,-11301783264886261),(-13392941481303054,-10878787173485114),(-14831055413896973,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-158055450218433)]

def boxR04RL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8393886087118751),(-11839963420357035,-11570873342621648),(-13392941481303054,-10878787173485114),(-14831055413896973,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-158055450218433)]

def boxR04RLL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,7074237752028440),(-10878787173485114,-8393886087118751),(-11839963420357035,-11570873342621648),(-13392941481303054,-10878787173485114),(-14831055413896973,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-158055450218433)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit

def boxR04RLR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,7074237752028440),(-10878787173485114,-8393886087118751),(-11839963420357035,-11570873342621648),(-13392941481303054,-10878787173485114),(-14831055413896973,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-158055450218433)]

def boxR04RLRL : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,3537118876014220),(-10878787173485114,-8393886087118751),(-11839963420357035,-11570873342621648),(-13392941481303054,-10878787173485114),(-14831055413896973,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-158055450218433)]

def ruleR04RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04RLRL : EfficientHigh.check ruleR04RLRL boxR04RLRL = true := by decide +kernel

theorem areaR04RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRL boxR04RLRL).symm.trans geometryR04RLRL) hit

def boxR04RLRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(3537118876014220,7074237752028440),(-10878787173485114,-8393886087118751),(-11839963420357035,-11570873342621648),(-13392941481303054,-10878787173485114),(-14831055413896973,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-158055450218433)]

def ruleR04RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RLRR : EfficientHigh.check ruleR04RLRR boxR04RLRR = true := by decide +kernel

theorem areaR04RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRR boxR04RLRR).symm.trans geometryR04RLRR) hit

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLR 2 hit with left | right
  · exact areaR04RLRL p w left
  · exact areaR04RLRR p w right

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 1 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8393886087118751),(-11570873342621648,-11301783264886261),(-13392941481303054,-10878787173485114),(-14831055413896973,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-158055450218433)]

def boxR04RRL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,7074237752028440),(-10878787173485114,-8393886087118751),(-11570873342621648,-11301783264886261),(-13392941481303054,-10878787173485114),(-14831055413896973,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-158055450218433)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,0) .done .done)) .done)

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit

def boxR04RRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,7074237752028440),(-10878787173485114,-8393886087118751),(-11570873342621648,-11301783264886261),(-13392941481303054,-10878787173485114),(-14831055413896973,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-158055450218433)]

def boxR04RRRL : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,3537118876014220),(-10878787173485114,-8393886087118751),(-11570873342621648,-11301783264886261),(-13392941481303054,-10878787173485114),(-14831055413896973,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-158055450218433)]

def ruleR04RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04RRRL : EfficientHigh.check ruleR04RRRL boxR04RRRL = true := by decide +kernel

theorem areaR04RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRL boxR04RRRL).symm.trans geometryR04RRRL) hit

def boxR04RRRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(3537118876014220,7074237752028440),(-10878787173485114,-8393886087118751),(-11570873342621648,-11301783264886261),(-13392941481303054,-10878787173485114),(-14831055413896973,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-158055450218433)]

def ruleR04RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRR : EfficientHigh.check ruleR04RRRR boxR04RRRR = true := by decide +kernel

theorem areaR04RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRR boxR04RRRR).symm.trans geometryR04RRRR) hit

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRR 2 hit with left | right
  · exact areaR04RRRL p w left
  · exact areaR04RRRR p w right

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

theorem source_R04 : stationaryView.lookup (768,23227,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8253787389334569),(-12378143575827809,-11839963420357035),(-13538666436029717,-10878787173485114),(-15218407495831318,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-587735604042538)]

def boxR05L : Box := [(57772941641565597,58362461454234633),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8253787389334569),(-12378143575827809,-11839963420357035),(-13538666436029717,-10878787173485114),(-15218407495831318,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-587735604042538)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8253787389334569),(-12378143575827809,-11839963420357035),(-13538666436029717,-10878787173485114),(-15218407495831318,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-587735604042538)]

def boxR05RL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8253787389334569),(-12378143575827809,-12109053498092422),(-13538666436029717,-10878787173485114),(-15218407495831318,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-587735604042538)]

def boxR05RLL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,7074237752028440),(-10878787173485114,-8253787389334569),(-12378143575827809,-12109053498092422),(-13538666436029717,-10878787173485114),(-15218407495831318,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-587735604042538)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit

def boxR05RLR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,7074237752028440),(-10878787173485114,-8253787389334569),(-12378143575827809,-12109053498092422),(-13538666436029717,-10878787173485114),(-15218407495831318,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-587735604042538)]

def boxR05RLRL : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,3537118876014220),(-10878787173485114,-8253787389334569),(-12378143575827809,-12109053498092422),(-13538666436029717,-10878787173485114),(-15218407495831318,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-587735604042538)]

def ruleR05RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05RLRL : EfficientHigh.check ruleR05RLRL boxR05RLRL = true := by decide +kernel

theorem areaR05RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRL boxR05RLRL).symm.trans geometryR05RLRL) hit

def boxR05RLRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(3537118876014220,7074237752028440),(-10878787173485114,-8253787389334569),(-12378143575827809,-12109053498092422),(-13538666436029717,-10878787173485114),(-15218407495831318,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-587735604042538)]

def ruleR05RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RLRR : EfficientHigh.check ruleR05RLRR boxR05RLRR = true := by decide +kernel

theorem areaR05RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRR boxR05RLRR).symm.trans geometryR05RLRR) hit

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLR 2 hit with left | right
  · exact areaR05RLRL p w left
  · exact areaR05RLRR p w right

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 1 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8253787389334569),(-12109053498092422,-11839963420357035),(-13538666436029717,-10878787173485114),(-15218407495831318,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-587735604042538)]

def boxR05RRL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,7074237752028440),(-10878787173485114,-8253787389334569),(-12109053498092422,-11839963420357035),(-13538666436029717,-10878787173485114),(-15218407495831318,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-587735604042538)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit

def boxR05RRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,7074237752028440),(-10878787173485114,-8253787389334569),(-12109053498092422,-11839963420357035),(-13538666436029717,-10878787173485114),(-15218407495831318,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-587735604042538)]

def boxR05RRRL : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,3537118876014220),(-10878787173485114,-8253787389334569),(-12109053498092422,-11839963420357035),(-13538666436029717,-10878787173485114),(-15218407495831318,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-587735604042538)]

def ruleR05RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05RRRL : EfficientHigh.check ruleR05RRRL boxR05RRRL = true := by decide +kernel

theorem areaR05RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRL boxR05RRRL).symm.trans geometryR05RRRL) hit

def boxR05RRRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(3537118876014220,7074237752028440),(-10878787173485114,-8253787389334569),(-12109053498092422,-11839963420357035),(-13538666436029717,-10878787173485114),(-15218407495831318,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-587735604042538)]

def ruleR05RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RRRR : EfficientHigh.check ruleR05RRRR boxR05RRRR = true := by decide +kernel

theorem areaR05RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRR boxR05RRRR).symm.trans geometryR05RRRR) hit

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRR 2 hit with left | right
  · exact areaR05RRRL p w left
  · exact areaR05RRRR p w right

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 1 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 4 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (768,23227,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12712549899390905,-10763603109415486),(-14871884687830744,-10878787173485114),(-12916323731298583,-11120147687594854),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06L : Box := [(56593902016227524,57772941641565597),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12712549899390905,-10763603109415486),(-14871884687830744,-10878787173485114),(-12916323731298583,-11120147687594854),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12712549899390905,-10763603109415486),(-14871884687830744,-10878787173485114),(-12916323731298583,-11120147687594854),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,1) .done (.branch (2,3) .done (.branch (1,1) .done .done))))

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (768,23227,7,0) = some boxR06 := by native_decide

def boxR07 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12378143575827809,-11839963420357035),(-10878787173485114,-8159090380113836),(-15738903997149245,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07L : Box := [(57772941641565597,58362461454234633),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12378143575827809,-11839963420357035),(-10878787173485114,-8159090380113836),(-15738903997149245,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12378143575827809,-11839963420357035),(-10878787173485114,-8159090380113836),(-15738903997149245,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12378143575827809,-12109053498092422),(-10878787173485114,-8159090380113836),(-15738903997149245,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RLL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12378143575827809,-12109053498092422),(-10878787173485114,-8159090380113836),(-15738903997149245,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit

def boxR07RLR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12378143575827809,-12109053498092422),(-10878787173485114,-8159090380113836),(-15738903997149245,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RLRL : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-12378143575827809,-12109053498092422),(-10878787173485114,-8159090380113836),(-15738903997149245,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RLRL : EfficientHigh.check ruleR07RLRL boxR07RLRL = true := by decide +kernel

theorem areaR07RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRL boxR07RLRL).symm.trans geometryR07RLRL) hit

def boxR07RLRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-12378143575827809,-12109053498092422),(-10878787173485114,-8159090380113836),(-15738903997149245,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR07RLRR : EfficientHigh.check ruleR07RLRR boxR07RLRR = true := by decide +kernel

theorem areaR07RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRR boxR07RLRR).symm.trans geometryR07RLRR) hit

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RLR 2 hit with left | right
  · exact areaR07RLRL p w left
  · exact areaR07RLRR p w right

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 1 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12109053498092422,-11839963420357035),(-10878787173485114,-8159090380113836),(-15738903997149245,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RRL : Box := [(58362461454234633,58951981266903670),(367860363105478894,371397481981493114),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12109053498092422,-11839963420357035),(-10878787173485114,-8159090380113836),(-15738903997149245,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit

def boxR07RRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12109053498092422,-11839963420357035),(-10878787173485114,-8159090380113836),(-15738903997149245,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RRRL : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-12109053498092422,-11839963420357035),(-10878787173485114,-8159090380113836),(-15738903997149245,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RRRL : EfficientHigh.check ruleR07RRRL boxR07RRRL = true := by decide +kernel

theorem areaR07RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRL boxR07RRRL).symm.trans geometryR07RRRL) hit

def boxR07RRRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-12109053498092422,-11839963420357035),(-10878787173485114,-8159090380113836),(-15738903997149245,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RRRRL : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-12109053498092422,-11839963420357035),(-10878787173485114,-8159090380113836),(-15738903997149245,-14327613864223914),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07RRRRL : EfficientHigh.check ruleR07RRRRL boxR07RRRRL = true := by decide +kernel

theorem areaR07RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRRL boxR07RRRRL).symm.trans geometryR07RRRRL) hit

def boxR07RRRRR : Box := [(58362461454234633,58951981266903670),(371397481981493114,374934600857507334),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-12109053498092422,-11839963420357035),(-10878787173485114,-8159090380113836),(-14327613864223914,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RRRRR : EfficientHigh.check ruleR07RRRRR boxR07RRRRR = true := by decide +kernel

theorem areaR07RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRRR boxR07RRRRR).symm.trans geometryR07RRRRR) hit

theorem areaR07RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRRR 6 hit with left | right
  · exact areaR07RRRRL p w left
  · exact areaR07RRRRR p w right

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRR 2 hit with left | right
  · exact areaR07RRRL p w left
  · exact areaR07RRRR p w right

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 1 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 4 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (768,23239,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-10652754030203179),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 12]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (768,23239,7,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-2719696793371279,-1457882933518225),(-12893627030328516,-11992350820228443),(-6903428797639741,-5439393586742557),(-16362792337272492,-15594729721846277),(-2719696793371279,0),(-2152720621883098,-1290276249210064)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (768,23239,10,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-8610882487532389,-5367217097674466),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10L : Box := [(56593902016227524,57772941641565597),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-8610882487532389,-5367217097674466),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-8610882487532389,-5367217097674466),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-21757574346970227,-16318180760227671),(-8610882487532389,-5367217097674466),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit

def boxR10RR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-21757574346970227,-16318180760227671),(-8610882487532389,-5367217097674466),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-21757574346970227,-16318180760227671),(-8610882487532389,-5367217097674466),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit

def boxR10RRR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-21757574346970227,-16318180760227671),(-8610882487532389,-5367217097674466),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRRL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-21757574346970227,-19037877553598949),(-8610882487532389,-5367217097674466),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RRRL : EfficientHigh.check ruleR10RRRL boxR10RRRL = true := by decide +kernel

theorem areaR10RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRL boxR10RRRL).symm.trans geometryR10RRRL) hit

def boxR10RRRR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-5367217097674466),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRR : EfficientHigh.check ruleR10RRRR boxR10RRRR = true := by decide +kernel

theorem areaR10RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRR boxR10RRRR).symm.trans geometryR10RRRR) hit

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRR 5 hit with left | right
  · exact areaR10RRRL p w left
  · exact areaR10RRRR p w right

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 4 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 4 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (768,23259,6,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11L : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (768,23271,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-10878787173485114,-8159090380113836),(-8610882487532389,-6756187030558578),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12L : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-10878787173485114,-8159090380113836),(-8610882487532389,-6756187030558578),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-10878787173485114,-8159090380113836),(-8610882487532389,-6756187030558578),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10494513031680099),(-10878787173485114,-8159090380113836),(-8610882487532389,-6756187030558578),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10494513031680099,-10225422953944712),(-10878787173485114,-8159090380113836),(-8610882487532389,-6756187030558578),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10494513031680099,-10225422953944712),(-10878787173485114,-8159090380113836),(-8610882487532389,-6756187030558578),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit

def boxR12RRR : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10494513031680099,-10225422953944712),(-10878787173485114,-8159090380113836),(-8610882487532389,-6756187030558578),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 1 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 4 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (768,23271,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-4716102516219928),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13L : Box := [(56593902016227524,57772941641565597),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-4716102516219928),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-4716102516219928),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-8610882487532389,-4716102516219928),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-4716102516219928),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 4 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (768,23299,5,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-4770806479885701),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨35429599794981376,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨36627994242946560,[1, 8, 5, 0, 6, 2]⟩,.terminal⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (768,23299,6,0) = some boxR14 := by native_decide

def boxR15 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-9687242798473938,-9149062643003164),(-8159090380113836,-5439393586742557),(-8610882487532389,-5654999996167202),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15L : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-9687242798473938,-9149062643003164),(-8159090380113836,-5439393586742557),(-8610882487532389,-5654999996167202),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-9687242798473938,-9149062643003164),(-8159090380113836,-5439393586742557),(-8610882487532389,-5654999996167202),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15RL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-9687242798473938,-9418152720738551),(-8159090380113836,-5439393586742557),(-8610882487532389,-5654999996167202),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit

def boxR15RR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-9418152720738551,-9149062643003164),(-8159090380113836,-5439393586742557),(-8610882487532389,-5654999996167202),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15RRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-9418152720738551,-9149062643003164),(-8159090380113836,-5439393586742557),(-8610882487532389,-5654999996167202),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit

def boxR15RRR : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-9418152720738551,-9149062643003164),(-8159090380113836,-5439393586742557),(-8610882487532389,-5654999996167202),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 1 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 4 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (768,23333,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0768B012
