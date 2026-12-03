import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-14287753404641983,-13598483966856393),(-11828218753104793,-11318837135667216),(-10878787173485114,-10161674321075296),(-10067983596155303,-9638284707356747),(-2719696793371279,0),(-2152720621883098,-899779573871904)]

def boxR00L : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(-14287753404641983,-13598483966856393),(-11828218753104793,-11318837135667216),(-10878787173485114,-10161674321075296),(-10067983596155303,-9638284707356747),(-2719696793371279,0),(-2152720621883098,-899779573871904)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-14287753404641983,-13598483966856393),(-11828218753104793,-11318837135667216),(-10878787173485114,-10161674321075296),(-10067983596155303,-9638284707356747),(-2719696793371279,0),(-2152720621883098,-899779573871904)]

def boxR00RL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-14287753404641983,-13598483966856393),(-11828218753104793,-11573527944386005),(-10878787173485114,-10161674321075296),(-10067983596155303,-9638284707356747),(-2719696793371279,0),(-2152720621883098,-899779573871904)]

def boxR00RLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,7074237752028440),(-14287753404641983,-13598483966856393),(-11828218753104793,-11573527944386005),(-10878787173485114,-10161674321075296),(-10067983596155303,-9638284707356747),(-2719696793371279,0),(-2152720621883098,-899779573871904)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit

def boxR00RLR : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(0,7074237752028440),(-14287753404641983,-13598483966856393),(-11828218753104793,-11573527944386005),(-10878787173485114,-10161674321075296),(-10067983596155303,-9638284707356747),(-2719696793371279,0),(-2152720621883098,-899779573871904)]

def boxR00RLRL : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(0,3537118876014220),(-14287753404641983,-13598483966856393),(-11828218753104793,-11573527944386005),(-10878787173485114,-10161674321075296),(-10067983596155303,-9638284707356747),(-2719696793371279,0),(-2152720621883098,-899779573871904)]

def ruleR00RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR00RLRL : EfficientHigh.check ruleR00RLRL boxR00RLRL = true := by decide +kernel

theorem areaR00RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRL boxR00RLRL).symm.trans geometryR00RLRL) hit

def boxR00RLRR : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-14287753404641983,-13598483966856393),(-11828218753104793,-11573527944386005),(-10878787173485114,-10161674321075296),(-10067983596155303,-9638284707356747),(-2719696793371279,0),(-2152720621883098,-899779573871904)]

def ruleR00RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRR : EfficientHigh.check ruleR00RLRR boxR00RLRR = true := by decide +kernel

theorem areaR00RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRR boxR00RLRR).symm.trans geometryR00RLRR) hit

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLR 2 hit with left | right
  · exact areaR00RLRL p w left
  · exact areaR00RLRR p w right

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 1 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-14287753404641983,-13598483966856393),(-11573527944386005,-11318837135667216),(-10878787173485114,-10161674321075296),(-10067983596155303,-9638284707356747),(-2719696793371279,0),(-2152720621883098,-899779573871904)]

def boxR00RRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,7074237752028440),(-14287753404641983,-13598483966856393),(-11573527944386005,-11318837135667216),(-10878787173485114,-10161674321075296),(-10067983596155303,-9638284707356747),(-2719696793371279,0),(-2152720621883098,-899779573871904)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit

def boxR00RRR : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(0,7074237752028440),(-14287753404641983,-13598483966856393),(-11573527944386005,-11318837135667216),(-10878787173485114,-10161674321075296),(-10067983596155303,-9638284707356747),(-2719696793371279,0),(-2152720621883098,-899779573871904)]

def boxR00RRRL : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(0,3537118876014220),(-14287753404641983,-13598483966856393),(-11573527944386005,-11318837135667216),(-10878787173485114,-10161674321075296),(-10067983596155303,-9638284707356747),(-2719696793371279,0),(-2152720621883098,-899779573871904)]

def ruleR00RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR00RRRL : EfficientHigh.check ruleR00RRRL boxR00RRRL = true := by decide +kernel

theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRL boxR00RRRL).symm.trans geometryR00RRRL) hit

def boxR00RRRR : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-14287753404641983,-13598483966856393),(-11573527944386005,-11318837135667216),(-10878787173485114,-10161674321075296),(-10067983596155303,-9638284707356747),(-2719696793371279,0),(-2152720621883098,-899779573871904)]

def ruleR00RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRR : EfficientHigh.check ruleR00RRRR boxR00RRRR = true := by decide +kernel

theorem areaR00RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRR boxR00RRRR).symm.trans geometryR00RRRR) hit

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRR 2 hit with left | right
  · exact areaR00RRRL p w left
  · exact areaR00RRRR p w right

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 4 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (768,23167,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01L : Box := [(56593902016227524,57772941641565597),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-16318180760227671,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-16318180760227671,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-16318180760227671,-13598483966856393),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR01RRLL : EfficientHigh.check ruleR01RRLL boxR01RRLL = true := by decide +kernel

theorem areaR01RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLL boxR01RRLL).symm.trans geometryR01RRLL) hit

def boxR01RRLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-13598483966856393,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRLRL : Box := [(57772941641565597,58362461454234633),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-13598483966856393,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RRLRL : EfficientHigh.check ruleR01RRLRL boxR01RRLRL = true := by decide +kernel

theorem areaR01RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRL boxR01RRLRL).symm.trans geometryR01RRLRL) hit

def boxR01RRLRR : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-13598483966856393,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRLRRL : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11570873342621648),(-13598483966856393,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01RRLRRL : EfficientHigh.check ruleR01RRLRRL boxR01RRLRRL = true := by decide +kernel

theorem areaR01RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRL boxR01RRLRRL).symm.trans geometryR01RRLRRL) hit

def boxR01RRLRRR : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11570873342621648,-11301783264886261),(-13598483966856393,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRLRRRL : Box := [(58362461454234633,58951981266903670),(360786125353450453,364323244229464673),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11570873342621648,-11301783264886261),(-13598483966856393,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRLRRRLL : Box := [(58362461454234633,58951981266903670),(360786125353450453,364323244229464673),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-11570873342621648,-11301783264886261),(-13598483966856393,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RRLRRRLL : EfficientHigh.check ruleR01RRLRRRLL boxR01RRLRRRLL = true := by decide +kernel

theorem areaR01RRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRRLL boxR01RRLRRRLL).symm.trans geometryR01RRLRRRLL) hit

def boxR01RRLRRRLR : Box := [(58362461454234633,58951981266903670),(360786125353450453,364323244229464673),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-11570873342621648,-11301783264886261),(-13598483966856393,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRLRRRLR : EfficientHigh.check ruleR01RRLRRRLR boxR01RRLRRRLR = true := by decide +kernel

theorem areaR01RRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRRLR boxR01RRLRRRLR).symm.trans geometryR01RRLRRRLR) hit

theorem areaR01RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRRL 2 hit with left | right
  · exact areaR01RRLRRRLL p w left
  · exact areaR01RRLRRRLR p w right

def boxR01RRLRRRR : Box := [(58362461454234633,58951981266903670),(364323244229464673,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11570873342621648,-11301783264886261),(-13598483966856393,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RRLRRRR : EfficientHigh.check ruleR01RRLRRRR boxR01RRLRRRR = true := by decide +kernel

theorem areaR01RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRRR boxR01RRLRRRR).symm.trans geometryR01RRLRRRR) hit

theorem areaR01RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRR 1 hit with left | right
  · exact areaR01RRLRRRL p w left
  · exact areaR01RRLRRRR p w right

theorem areaR01RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRR 4 hit with left | right
  · exact areaR01RRLRRL p w left
  · exact areaR01RRLRRR p w right

theorem areaR01RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLR 0 hit with left | right
  · exact areaR01RRLRL p w left
  · exact areaR01RRLRR p w right

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRL 5 hit with left | right
  · exact areaR01RRLL p w left
  · exact areaR01RRLR p w right

def boxR01RRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR01RRRL : EfficientHigh.check ruleR01RRRL boxR01RRRL = true := by decide +kernel

theorem areaR01RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRL boxR01RRRL).symm.trans geometryR01RRRL) hit

def boxR01RRRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRRRL : Box := [(57772941641565597,58362461454234633),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RRRRL : EfficientHigh.check ruleR01RRRRL boxR01RRRRL = true := by decide +kernel

theorem areaR01RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRL boxR01RRRRL).symm.trans geometryR01RRRRL) hit

def boxR01RRRRR : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRRRRL : Box := [(58362461454234633,58951981266903670),(360786125353450453,364323244229464673),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRRRRLL : Box := [(58362461454234633,58951981266903670),(360786125353450453,364323244229464673),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRRRLL : EfficientHigh.check ruleR01RRRRRLL boxR01RRRRRLL = true := by decide +kernel

theorem areaR01RRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRRLL boxR01RRRRRLL).symm.trans geometryR01RRRRRLL) hit

def boxR01RRRRRLR : Box := [(58362461454234633,58951981266903670),(360786125353450453,364323244229464673),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRRRRLRL : Box := [(58362461454234633,58951981266903670),(360786125353450453,364323244229464673),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-11372109314939456),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RRRRRLRL : EfficientHigh.check ruleR01RRRRRLRL boxR01RRRRRLRL = true := by decide +kernel

theorem areaR01RRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRRLRL boxR01RRRRRLRL).symm.trans geometryR01RRRRRLRL) hit

def boxR01RRRRRLRR : Box := [(58362461454234633,58951981266903670),(360786125353450453,364323244229464673),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-13598483966856393,-10878787173485114),(-11372109314939456,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRRRLRR : EfficientHigh.check ruleR01RRRRRLRR boxR01RRRRRLRR = true := by decide +kernel

theorem areaR01RRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRRLRR boxR01RRRRRLRR).symm.trans geometryR01RRRRRLRR) hit

theorem areaR01RRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRRRLR 6 hit with left | right
  · exact areaR01RRRRRLRL p w left
  · exact areaR01RRRRRLRR p w right

theorem areaR01RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRRRL 2 hit with left | right
  · exact areaR01RRRRRLL p w left
  · exact areaR01RRRRRLR p w right

def boxR01RRRRRR : Box := [(58362461454234633,58951981266903670),(364323244229464673,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRRRRRL : Box := [(58362461454234633,58951981266903670),(364323244229464673,367860363105478894),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRRRRL : EfficientHigh.check ruleR01RRRRRRL boxR01RRRRRRL = true := by decide +kernel

theorem areaR01RRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRRRL boxR01RRRRRRL).symm.trans geometryR01RRRRRRL) hit

def boxR01RRRRRRR : Box := [(58362461454234633,58951981266903670),(364323244229464673,367860363105478894),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRRRRR : EfficientHigh.check ruleR01RRRRRRR boxR01RRRRRRR = true := by decide +kernel

theorem areaR01RRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRRRR boxR01RRRRRRR).symm.trans geometryR01RRRRRRR) hit

theorem areaR01RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRRRR 2 hit with left | right
  · exact areaR01RRRRRRL p w left
  · exact areaR01RRRRRRR p w right

theorem areaR01RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRRR 1 hit with left | right
  · exact areaR01RRRRRL p w left
  · exact areaR01RRRRRR p w right

theorem areaR01RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRR 0 hit with left | right
  · exact areaR01RRRRL p w left
  · exact areaR01RRRRR p w right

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

theorem source_R01 : stationaryView.lookup (768,23180,10,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-5439393586742557,-929788679484939),(-11367909077782986,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-6485904039353)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (768,23199,11,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03L : Box := [(56593902016227524,57772941641565597),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-10878787173485114,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 12]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-10878787173485114,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 12]⟩,.terminal⟩] (.branch (1,0) (.branch (2,3) .done (.branch (2,1) (.branch (0,0) .done (.branch (1,1) (.branch (1,3) .done .done) .done)) .done)) .done)

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit

def boxR03RRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RRRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRL : EfficientHigh.check ruleR03RRRL boxR03RRRL = true := by decide +kernel

theorem areaR03RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRL boxR03RRRL).symm.trans geometryR03RRRL) hit

def boxR03RRRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-8159090380113836,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR03RRRR : EfficientHigh.check ruleR03RRRR boxR03RRRR = true := by decide +kernel

theorem areaR03RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRR boxR03RRRR).symm.trans geometryR03RRRR) hit

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRR 5 hit with left | right
  · exact areaR03RRRL p w left
  · exact areaR03RRRR p w right

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 4 hit with left | right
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

theorem source_R03 : stationaryView.lookup (768,23199,22,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (768,23199,23,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05L : Box := [(56593902016227524,57772941641565597),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-11839963420357035),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨33207658230729216,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12175088568320256,[0, 2, 1, 8, 12]⟩,.terminal⟩,⟨⟨26674847238878464,[0, 6, 2, 1, 12]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RRL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-11839963420357035,-11301783264886261),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RRLL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-11839963420357035,-11301783264886261),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RRLL : EfficientHigh.check ruleR05RRLL boxR05RRLL = true := by decide +kernel

theorem areaR05RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLL boxR05RRLL).symm.trans geometryR05RRLL) hit

def boxR05RRLR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-11839963420357035,-11301783264886261),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RRLRL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-11839963420357035,-11301783264886261),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RRLRLL : Box := [(57772941641565597,58362461454234633),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-11839963420357035,-11301783264886261),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RRLRLL : EfficientHigh.check ruleR05RRLRLL boxR05RRLRLL = true := by decide +kernel

theorem areaR05RRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLRLL boxR05RRLRLL).symm.trans geometryR05RRLRLL) hit

def boxR05RRLRLR : Box := [(58362461454234633,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-11839963420357035,-11301783264886261),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RRLRLRL : Box := [(58362461454234633,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-11839963420357035,-11570873342621648),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RRLRLRL : FullHigh.Rule := .corner [⟨⟨32234259042195968,[2, 1, 11, 12, 0, 6]⟩,.terminal⟩,⟨⟨36502212541345792,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨3321122454386176,[0, 6, 2, 1, 12]⟩,.terminal⟩] .done

theorem geometryR05RRLRLRL : EfficientHigh.check ruleR05RRLRLRL boxR05RRLRLRL = true := by decide +kernel

theorem areaR05RRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLRLRL boxR05RRLRLRL).symm.trans geometryR05RRLRLRL) hit

def boxR05RRLRLRR : Box := [(58362461454234633,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-11570873342621648,-11301783264886261),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RRLRLRRL : Box := [(58362461454234633,58951981266903670),(353711887601422013,357249006477436233),(0,7074237752028440),(-2719696793371279,0),(-11570873342621648,-11301783264886261),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RRLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RRLRLRRL : EfficientHigh.check ruleR05RRLRLRRL boxR05RRLRLRRL = true := by decide +kernel

theorem areaR05RRLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLRLRRL boxR05RRLRLRRL).symm.trans geometryR05RRLRLRRL) hit

def boxR05RRLRLRRR : Box := [(58362461454234633,58951981266903670),(357249006477436233,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-11570873342621648,-11301783264886261),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RRLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR05RRLRLRRR : EfficientHigh.check ruleR05RRLRLRRR boxR05RRLRLRRR = true := by decide +kernel

theorem areaR05RRLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLRLRRR boxR05RRLRLRRR).symm.trans geometryR05RRLRLRRR) hit

theorem areaR05RRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRLRLRR 1 hit with left | right
  · exact areaR05RRLRLRRL p w left
  · exact areaR05RRLRLRRR p w right

theorem areaR05RRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRLRLR 4 hit with left | right
  · exact areaR05RRLRLRL p w left
  · exact areaR05RRLRLRR p w right

theorem areaR05RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRLRL 0 hit with left | right
  · exact areaR05RRLRLL p w left
  · exact areaR05RRLRLR p w right

def boxR05RRLRR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-11839963420357035,-11301783264886261),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RRLRR : EfficientHigh.check ruleR05RRLRR boxR05RRLRR = true := by decide +kernel

theorem areaR05RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLRR boxR05RRLRR).symm.trans geometryR05RRLRR) hit

theorem areaR05RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRLR 6 hit with left | right
  · exact areaR05RRLRL p w left
  · exact areaR05RRLRR p w right

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRL 5 hit with left | right
  · exact areaR05RRLL p w left
  · exact areaR05RRLR p w right

def boxR05RRR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RRRL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RRRL : EfficientHigh.check ruleR05RRRL boxR05RRRL = true := by decide +kernel

theorem areaR05RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRL boxR05RRRL).symm.trans geometryR05RRRL) hit

def boxR05RRRR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RRRRL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RRRRLL : Box := [(57772941641565597,58362461454234633),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RRRRLL : EfficientHigh.check ruleR05RRRRLL boxR05RRRRLL = true := by decide +kernel

theorem areaR05RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRLL boxR05RRRRLL).symm.trans geometryR05RRRRLL) hit

def boxR05RRRRLR : Box := [(58362461454234633,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RRRRLRL : Box := [(58362461454234633,58951981266903670),(353711887601422013,357249006477436233),(0,7074237752028440),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RRRRLRL : EfficientHigh.check ruleR05RRRRLRL boxR05RRRRLRL = true := by decide +kernel

theorem areaR05RRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRLRL boxR05RRRRLRL).symm.trans geometryR05RRRRLRL) hit

def boxR05RRRRLRR : Box := [(58362461454234633,58951981266903670),(357249006477436233,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05RRRRLRR : EfficientHigh.check ruleR05RRRRLRR boxR05RRRRLRR = true := by decide +kernel

theorem areaR05RRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRLRR boxR05RRRRLRR).symm.trans geometryR05RRRRLRR) hit

theorem areaR05RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRRRLR 1 hit with left | right
  · exact areaR05RRRRLRL p w left
  · exact areaR05RRRRLRR p w right

theorem areaR05RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRRRL 0 hit with left | right
  · exact areaR05RRRRLL p w left
  · exact areaR05RRRRLR p w right

def boxR05RRRRR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RRRRR : EfficientHigh.check ruleR05RRRRR boxR05RRRRR = true := by decide +kernel

theorem areaR05RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRR boxR05RRRRR).symm.trans geometryR05RRRRR) hit

theorem areaR05RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRRR 6 hit with left | right
  · exact areaR05RRRRL p w left
  · exact areaR05RRRRR p w right

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRR 5 hit with left | right
  · exact areaR05RRRL p w left
  · exact areaR05RRRR p w right

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 4 hit with left | right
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

theorem source_R05 : stationaryView.lookup (768,23199,25,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06L : Box := [(56593902016227524,57772941641565597),(360786125353450453,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12916323731298583,-11839963420357035),(-10878787173485114,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12916323731298583,-12378143575827809),(-10878787173485114,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit

def boxR06RLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(-10878787173485114,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RLRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(-10878787173485114,-8159090380113836),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRL : EfficientHigh.check ruleR06RLRL boxR06RLRL = true := by decide +kernel

theorem areaR06RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRL boxR06RLRL).symm.trans geometryR06RLRL) hit

def boxR06RLRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(-8159090380113836,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RLRRL : Box := [(57772941641565597,58362461454234633),(360786125353450453,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(-8159090380113836,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RLRRL : EfficientHigh.check ruleR06RLRRL boxR06RLRRL = true := by decide +kernel

theorem areaR06RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRRL boxR06RLRRL).symm.trans geometryR06RLRRL) hit

def boxR06RLRRR : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(-8159090380113836,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,1) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)) .done)

theorem geometryR06RLRRR : EfficientHigh.check ruleR06RLRRR boxR06RLRRR = true := by decide +kernel

theorem areaR06RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRRR boxR06RLRRR).symm.trans geometryR06RLRRR) hit

theorem areaR06RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRR 0 hit with left | right
  · exact areaR06RLRRL p w left
  · exact areaR06RLRRR p w right

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLR 5 hit with left | right
  · exact areaR06RLRL p w left
  · exact areaR06RLRR p w right

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 4 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-11839963420357035,-11301783264886261),(-10878787173485114,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RRLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-11839963420357035,-11301783264886261),(-10878787173485114,-8159090380113836),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLL : EfficientHigh.check ruleR06RRLL boxR06RRLL = true := by decide +kernel

theorem areaR06RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLL boxR06RRLL).symm.trans geometryR06RRLL) hit

def boxR06RRLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-11839963420357035,-11301783264886261),(-8159090380113836,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLR : EfficientHigh.check ruleR06RRLR boxR06RRLR = true := by decide +kernel

theorem areaR06RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLR boxR06RRLR).symm.trans geometryR06RRLR) hit

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRL 5 hit with left | right
  · exact areaR06RRLL p w left
  · exact areaR06RRLR p w right

def boxR06RRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RRRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR06RRRL : EfficientHigh.check ruleR06RRRL boxR06RRRL = true := by decide +kernel

theorem areaR06RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRL boxR06RRRL).symm.trans geometryR06RRRL) hit

def boxR06RRRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(-8159090380113836,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRR : EfficientHigh.check ruleR06RRRR boxR06RRRR = true := by decide +kernel

theorem areaR06RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRR boxR06RRRR).symm.trans geometryR06RRRR) hit

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRR 5 hit with left | right
  · exact areaR06RRRL p w left
  · exact areaR06RRRR p w right

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 4 hit with left | right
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

theorem source_R06 : stationaryView.lookup (768,23199,26,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-10763603109415486),(-9800763773273170,-5439393586742557),(-12916323731298583,-10882055705950673),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07L : Box := [(56593902016227524,57772941641565597),(360786125353450453,367860363105478894),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-10763603109415486),(-9800763773273170,-5439393586742557),(-12916323731298583,-10882055705950673),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-10763603109415486),(-9800763773273170,-5439393586742557),(-12916323731298583,-10882055705950673),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (768,23199,27,0) = some boxR07 := by native_decide

def boxR08 : Box := [(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-2719696793371279,-1606980904221803),(-12249006999824617,-11839963420357035),(-6779322562276337,-5439393586742557),(-11036901710930658,-9623662780374571),(-1359848396685640,-679924198342820),(-2152720621883098,-1476869388971278)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (768,23204,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-2719696793371279,-1980925950209451),(-12139440545786186,-11839963420357035),(-6371823177048987,-5439393586742557),(-10898584276871094,-9902720945381195),(-1359848396685640,-679924198342820),(-2152720621883098,-1673533298075234)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (768,23204,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-2719696793371279,0),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-11256647108556843,-8986683737142453),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (768,23204,6,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-2719696793371279,0),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-11535503512300160,-8848603372567274),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (768,23204,8,0) = some boxR11 := by native_decide

def boxR12 : Box := [(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-8159090380113836,-5439393586742557),(-12319154347044599,-8610882487532389),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (768,23205,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(-8159090380113836,-5439393586742557),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-11832862144464597,-8610882487532389),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (768,23205,5,0) = some boxR13 := by native_decide

def boxR14 : Box := [(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-11437193895602334,-9470974179760082),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (768,23206,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-11852697438375417,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (768,23206,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0768B011
