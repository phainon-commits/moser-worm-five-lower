import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0519B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,7343155221224613),(-5439393586742557,0),(0,7641753244006502)]

def boxR00L : Box := [(9432317002704587,11790396253380733),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,7343155221224613),(-5439393586742557,0),(0,7641753244006502)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(11790396253380733,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,7343155221224613),(-5439393586742557,0),(0,7641753244006502)]

def boxR00RL : Box := [(11790396253380733,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-3229080932824647),(-21757574346970227,-10878787173485114),(0,7343155221224613),(-5439393586742557,0),(0,7641753244006502)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(11790396253380733,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-3229080932824647,-2152720621883098),(-21757574346970227,-10878787173485114),(0,7343155221224613),(-5439393586742557,0),(0,7641753244006502)]

def boxR00RRL : Box := [(11790396253380733,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-23117422743655867),(-3229080932824647,-2152720621883098),(-21757574346970227,-10878787173485114),(0,7343155221224613),(-5439393586742557,0),(0,7641753244006502)]

def boxR00RRLL : Box := [(11790396253380733,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-23117422743655867),(-3229080932824647,-2152720621883098),(-21757574346970227,-16318180760227671),(0,7343155221224613),(-5439393586742557,0),(0,7641753244006502)]

def boxR00RRLLL : Box := [(11790396253380733,12969435878718806),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-23117422743655867),(-3229080932824647,-2152720621883098),(-21757574346970227,-16318180760227671),(0,7343155221224613),(-5439393586742557,0),(0,7641753244006502)]

def ruleR00RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RRLLL : EfficientHigh.check ruleR00RRLLL boxR00RRLLL = true := by decide +kernel

theorem areaR00RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLL boxR00RRLLL).symm.trans geometryR00RRLLL) hit

def boxR00RRLLR : Box := [(12969435878718806,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-23117422743655867),(-3229080932824647,-2152720621883098),(-21757574346970227,-16318180760227671),(0,7343155221224613),(-5439393586742557,0),(0,7641753244006502)]

def boxR00RRLLRL : Box := [(12969435878718806,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-23117422743655867),(-3229080932824647,-2690900777353873),(-21757574346970227,-16318180760227671),(0,7343155221224613),(-5439393586742557,0),(0,7641753244006502)]

def ruleR00RRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RRLLRL : EfficientHigh.check ruleR00RRLLRL boxR00RRLLRL = true := by decide +kernel

theorem areaR00RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRL boxR00RRLLRL).symm.trans geometryR00RRLLRL) hit

def boxR00RRLLRR : Box := [(12969435878718806,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-23117422743655867),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(0,7343155221224613),(-5439393586742557,0),(0,7641753244006502)]

def boxR00RRLLRRL : Box := [(12969435878718806,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-23797346941998687),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(0,7343155221224613),(-5439393586742557,0),(0,7641753244006502)]

def boxR00RRLLRRLL : Box := [(12969435878718806,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-23797346941998687),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(0,7343155221224613),(-5439393586742557,0),(0,3820876622003251)]

def boxR00RRLLRRLLL : Box := [(12969435878718806,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-23797346941998687),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(0,3671577610612306),(-5439393586742557,0),(0,3820876622003251)]

def ruleR00RRLLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLLRRLLL : EfficientHigh.check ruleR00RRLLRRLLL boxR00RRLLRRLLL = true := by decide +kernel

theorem areaR00RRLLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRRLLL boxR00RRLLRRLLL).symm.trans geometryR00RRLLRRLLL) hit

def boxR00RRLLRRLLR : Box := [(12969435878718806,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-23797346941998687),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(3671577610612306,7343155221224613),(-5439393586742557,0),(0,3820876622003251)]

def boxR00RRLLRRLLRL : Box := [(12969435878718806,14148475504056880),(325414936593308252,332489174345336692),(0,14148475504056880),(-24477271140341506,-23797346941998687),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(3671577610612306,7343155221224613),(-5439393586742557,0),(0,3820876622003251)]

def ruleR00RRLLRRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 5, 0]⟩,.terminal⟩] .done

theorem geometryR00RRLLRRLLRL : EfficientHigh.check ruleR00RRLLRRLLRL boxR00RRLLRRLLRL = true := by decide +kernel

theorem areaR00RRLLRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRRLLRL boxR00RRLLRRLLRL).symm.trans geometryR00RRLLRRLLRL) hit

def boxR00RRLLRRLLRR : Box := [(12969435878718806,14148475504056880),(332489174345336692,339563412097365133),(0,14148475504056880),(-24477271140341506,-23797346941998687),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(3671577610612306,7343155221224613),(-5439393586742557,0),(0,3820876622003251)]

def ruleR00RRLLRRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR00RRLLRRLLRR : EfficientHigh.check ruleR00RRLLRRLLRR boxR00RRLLRRLLRR = true := by decide +kernel

theorem areaR00RRLLRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRRLLRR boxR00RRLLRRLLRR).symm.trans geometryR00RRLLRRLLRR) hit

theorem areaR00RRLLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLRRLLR 1 hit with left | right
  · exact areaR00RRLLRRLLRL p w left
  · exact areaR00RRLLRRLLRR p w right

theorem areaR00RRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLRRLL 6 hit with left | right
  · exact areaR00RRLLRRLLL p w left
  · exact areaR00RRLLRRLLR p w right

def boxR00RRLLRRLR : Box := [(12969435878718806,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-23797346941998687),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(0,7343155221224613),(-5439393586742557,0),(3820876622003251,7641753244006502)]

def boxR00RRLLRRLRL : Box := [(12969435878718806,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-23797346941998687),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(0,3671577610612306),(-5439393586742557,0),(3820876622003251,7641753244006502)]

def ruleR00RRLLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 11, 4, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLLRRLRL : EfficientHigh.check ruleR00RRLLRRLRL boxR00RRLLRRLRL = true := by decide +kernel

theorem areaR00RRLLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRRLRL boxR00RRLLRRLRL).symm.trans geometryR00RRLLRRLRL) hit

def boxR00RRLLRRLRR : Box := [(12969435878718806,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-23797346941998687),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(3671577610612306,7343155221224613),(-5439393586742557,0),(3820876622003251,7641753244006502)]

def boxR00RRLLRRLRRL : Box := [(12969435878718806,14148475504056880),(325414936593308252,332489174345336692),(0,14148475504056880),(-24477271140341506,-23797346941998687),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(3671577610612306,7343155221224613),(-5439393586742557,0),(3820876622003251,7641753244006502)]

def ruleR00RRLLRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 5, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RRLLRRLRRL : EfficientHigh.check ruleR00RRLLRRLRRL boxR00RRLLRRLRRL = true := by decide +kernel

theorem areaR00RRLLRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRRLRRL boxR00RRLLRRLRRL).symm.trans geometryR00RRLLRRLRRL) hit

def boxR00RRLLRRLRRR : Box := [(12969435878718806,14148475504056880),(332489174345336692,339563412097365133),(0,14148475504056880),(-24477271140341506,-23797346941998687),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(3671577610612306,7343155221224613),(-5439393586742557,0),(3820876622003251,7641753244006502)]

def ruleR00RRLLRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 8, 5]⟩,.terminal⟩] .done

theorem geometryR00RRLLRRLRRR : EfficientHigh.check ruleR00RRLLRRLRRR boxR00RRLLRRLRRR = true := by decide +kernel

theorem areaR00RRLLRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRRLRRR boxR00RRLLRRLRRR).symm.trans geometryR00RRLLRRLRRR) hit

theorem areaR00RRLLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLRRLRR 1 hit with left | right
  · exact areaR00RRLLRRLRRL p w left
  · exact areaR00RRLLRRLRRR p w right

theorem areaR00RRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLRRLR 6 hit with left | right
  · exact areaR00RRLLRRLRL p w left
  · exact areaR00RRLLRRLRR p w right

theorem areaR00RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLRRL 8 hit with left | right
  · exact areaR00RRLLRRLL p w left
  · exact areaR00RRLLRRLR p w right

def boxR00RRLLRRR : Box := [(12969435878718806,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-23797346941998687,-23117422743655867),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(0,7343155221224613),(-5439393586742557,0),(0,7641753244006502)]

def ruleR00RRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RRLLRRR : EfficientHigh.check ruleR00RRLLRRR boxR00RRLLRRR = true := by decide +kernel

theorem areaR00RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRRR boxR00RRLLRRR).symm.trans geometryR00RRLLRRR) hit

theorem areaR00RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLRR 3 hit with left | right
  · exact areaR00RRLLRRL p w left
  · exact areaR00RRLLRRR p w right

theorem areaR00RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLR 4 hit with left | right
  · exact areaR00RRLLRL p w left
  · exact areaR00RRLLRR p w right

theorem areaR00RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLL 0 hit with left | right
  · exact areaR00RRLLL p w left
  · exact areaR00RRLLR p w right

def boxR00RRLR : Box := [(11790396253380733,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-23117422743655867),(-3229080932824647,-2152720621883098),(-16318180760227671,-10878787173485114),(0,7343155221224613),(-5439393586742557,0),(0,7641753244006502)]

def boxR00RRLRL : Box := [(11790396253380733,12969435878718806),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-23117422743655867),(-3229080932824647,-2152720621883098),(-16318180760227671,-10878787173485114),(0,7343155221224613),(-5439393586742557,0),(0,7641753244006502)]

def ruleR00RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RRLRL : EfficientHigh.check ruleR00RRLRL boxR00RRLRL = true := by decide +kernel

theorem areaR00RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLRL boxR00RRLRL).symm.trans geometryR00RRLRL) hit

def boxR00RRLRR : Box := [(12969435878718806,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-23117422743655867),(-3229080932824647,-2152720621883098),(-16318180760227671,-10878787173485114),(0,7343155221224613),(-5439393586742557,0),(0,7641753244006502)]

def boxR00RRLRRL : Box := [(12969435878718806,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-23117422743655867),(-3229080932824647,-2690900777353873),(-16318180760227671,-10878787173485114),(0,7343155221224613),(-5439393586742557,0),(0,7641753244006502)]

def ruleR00RRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RRLRRL : EfficientHigh.check ruleR00RRLRRL boxR00RRLRRL = true := by decide +kernel

theorem areaR00RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLRRL boxR00RRLRRL).symm.trans geometryR00RRLRRL) hit

def boxR00RRLRRR : Box := [(12969435878718806,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-23117422743655867),(-2690900777353873,-2152720621883098),(-16318180760227671,-10878787173485114),(0,7343155221224613),(-5439393586742557,0),(0,7641753244006502)]

def boxR00RRLRRRL : Box := [(12969435878718806,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-23797346941998687),(-2690900777353873,-2152720621883098),(-16318180760227671,-10878787173485114),(0,7343155221224613),(-5439393586742557,0),(0,7641753244006502)]

def boxR00RRLRRRLL : Box := [(12969435878718806,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-23797346941998687),(-2690900777353873,-2152720621883098),(-16318180760227671,-10878787173485114),(0,7343155221224613),(-5439393586742557,0),(0,3820876622003251)]

def ruleR00RRLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 11, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLRRRLL : EfficientHigh.check ruleR00RRLRRRLL boxR00RRLRRRLL = true := by decide +kernel

theorem areaR00RRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLRRRLL boxR00RRLRRRLL).symm.trans geometryR00RRLRRRLL) hit

def boxR00RRLRRRLR : Box := [(12969435878718806,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-23797346941998687),(-2690900777353873,-2152720621883098),(-16318180760227671,-10878787173485114),(0,7343155221224613),(-5439393586742557,0),(3820876622003251,7641753244006502)]

def ruleR00RRLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RRLRRRLR : EfficientHigh.check ruleR00RRLRRRLR boxR00RRLRRRLR = true := by decide +kernel

theorem areaR00RRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLRRRLR boxR00RRLRRRLR).symm.trans geometryR00RRLRRRLR) hit

theorem areaR00RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLRRRL 8 hit with left | right
  · exact areaR00RRLRRRLL p w left
  · exact areaR00RRLRRRLR p w right

def boxR00RRLRRRR : Box := [(12969435878718806,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-23797346941998687,-23117422743655867),(-2690900777353873,-2152720621883098),(-16318180760227671,-10878787173485114),(0,7343155221224613),(-5439393586742557,0),(0,7641753244006502)]

def ruleR00RRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RRLRRRR : EfficientHigh.check ruleR00RRLRRRR boxR00RRLRRRR = true := by decide +kernel

theorem areaR00RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLRRRR boxR00RRLRRRR).symm.trans geometryR00RRLRRRR) hit

theorem areaR00RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLRRR 3 hit with left | right
  · exact areaR00RRLRRRL p w left
  · exact areaR00RRLRRRR p w right

theorem areaR00RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLRR 4 hit with left | right
  · exact areaR00RRLRRL p w left
  · exact areaR00RRLRRR p w right

theorem areaR00RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLR 0 hit with left | right
  · exact areaR00RRLRL p w left
  · exact areaR00RRLRR p w right

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRL 5 hit with left | right
  · exact areaR00RRLL p w left
  · exact areaR00RRLR p w right

def boxR00RRR : Box := [(11790396253380733,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-23117422743655867,-21757574346970227),(-3229080932824647,-2152720621883098),(-21757574346970227,-10878787173485114),(0,7343155221224613),(-5439393586742557,0),(0,7641753244006502)]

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
  rcases closedChildren_cover (nativeCoord p) boxR00R 4 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (519,37,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(120130097324391,5584145763949708),(-10878787173485114,-5439393586742557),(0,3211116974630991)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 11, 5, 12, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (1,3) .done (.branch (1,0) .done .done)) .done) .done)

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (519,37,2,0) = some boxR01 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0519B000
