import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0000B006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9472394434938570),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(56593902016227524,57772941641565597),(28296951008113761,35371188760142201),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9472394434938570),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9472394434938570),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-10878787173485114,-5439393586742557),(-12916323731298583,-9472394434938570),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-12378143575827809),(-10878787173485114,-5439393586742557),(-12916323731298583,-9472394434938570),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00RLLL : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-12378143575827809),(-10878787173485114,-8159090380113836),(-12916323731298583,-9472394434938570),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00RLLL : FullHigh.Rule := .corner [⟨⟨19247423419628544,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨32146949368852480,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨20663221249446912,[0, 2, 10, 1, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR00RLLL : EfficientHigh.check ruleR00RLLL boxR00RLLL = true := by decide +kernel

theorem areaR00RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLLL boxR00RLLL).symm.trans geometryR00RLLL) hit

def boxR00RLLR : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-12378143575827809),(-8159090380113836,-5439393586742557),(-12916323731298583,-9472394434938570),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RLLR : EfficientHigh.check ruleR00RLLR boxR00RLLR = true := by decide +kernel

theorem areaR00RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLLR boxR00RLLR).symm.trans geometryR00RLLR) hit

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLL 5 hit with left | right
  · exact areaR00RLLL p w left
  · exact areaR00RLLR p w right

def boxR00RLR : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12378143575827809,-11839963420357035),(-10878787173485114,-5439393586742557),(-12916323731298583,-9472394434938570),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 4 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-11839963420357035,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9472394434938570),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit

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

theorem source_R00 : stationaryView.lookup (0,8606,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10225422953944712,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-10079595677434514),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(57772941641565597,58362461454234633),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10225422953944712,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-10079595677434514),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(58362461454234633,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10225422953944712,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-10079595677434514),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(58362461454234633,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10225422953944712,-9956332876209325),(-13598483966856393,-10878787173485114),(-12916323731298583,-10079595677434514),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01RLL : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10225422953944712,-9956332876209325),(-13598483966856393,-10878787173485114),(-12916323731298583,-10079595677434514),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01RLLL : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-10225422953944712,-9956332876209325),(-13598483966856393,-10878787173485114),(-12916323731298583,-10079595677434514),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR01RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RLLL : EfficientHigh.check ruleR01RLLL boxR01RLLL = true := by decide +kernel

theorem areaR01RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLL boxR01RLLL).symm.trans geometryR01RLLL) hit

def boxR01RLLR : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10225422953944712,-9956332876209325),(-13598483966856393,-10878787173485114),(-12916323731298583,-10079595677434514),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR01RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR01RLLR : EfficientHigh.check ruleR01RLLR boxR01RLLR = true := by decide +kernel

theorem areaR01RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLR boxR01RLLR).symm.trans geometryR01RLLR) hit

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLL 2 hit with left | right
  · exact areaR01RLLL p w left
  · exact areaR01RLLR p w right

def boxR01RLR : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10225422953944712,-9956332876209325),(-13598483966856393,-10878787173485114),(-12916323731298583,-10079595677434514),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01RLRL : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-10225422953944712,-9956332876209325),(-13598483966856393,-10878787173485114),(-12916323731298583,-10079595677434514),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR01RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR01RLRL : EfficientHigh.check ruleR01RLRL boxR01RLRL = true := by decide +kernel

theorem areaR01RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRL boxR01RLRL).symm.trans geometryR01RLRL) hit

def boxR01RLRR : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10225422953944712,-9956332876209325),(-13598483966856393,-10878787173485114),(-12916323731298583,-10079595677434514),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR01RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 7, 4]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR01RLRR : EfficientHigh.check ruleR01RLRR boxR01RLRR = true := by decide +kernel

theorem areaR01RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRR boxR01RLRR).symm.trans geometryR01RLRR) hit

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLR 2 hit with left | right
  · exact areaR01RLRL p w left
  · exact areaR01RLRR p w right

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(58362461454234633,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-9956332876209325,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-10079595677434514),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit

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

theorem source_R01 : stationaryView.lookup (0,8617,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10225422953944712),(-13598483966856393,-10878787173485114),(-12916323731298583,-10326924001482476),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(57772941641565597,58362461454234633),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10225422953944712),(-13598483966856393,-10878787173485114),(-12916323731298583,-10326924001482476),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(58362461454234633,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10225422953944712),(-13598483966856393,-10878787173485114),(-12916323731298583,-10326924001482476),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(58362461454234633,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10494513031680099),(-13598483966856393,-10878787173485114),(-12916323731298583,-10326924001482476),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10494513031680099),(-13598483966856393,-10878787173485114),(-12916323731298583,-10326924001482476),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RLLL : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-10763603109415486,-10494513031680099),(-13598483966856393,-10878787173485114),(-12916323731298583,-10326924001482476),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR02RLLL : EfficientHigh.check ruleR02RLLL boxR02RLLL = true := by decide +kernel

theorem areaR02RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLL boxR02RLLL).symm.trans geometryR02RLLL) hit

def boxR02RLLR : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10494513031680099),(-13598483966856393,-10878787173485114),(-12916323731298583,-10326924001482476),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR02RLLR : EfficientHigh.check ruleR02RLLR boxR02RLLR = true := by decide +kernel

theorem areaR02RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLR boxR02RLLR).symm.trans geometryR02RLLR) hit

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLL 2 hit with left | right
  · exact areaR02RLLL p w left
  · exact areaR02RLLR p w right

def boxR02RLR : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10494513031680099),(-13598483966856393,-10878787173485114),(-12916323731298583,-10326924001482476),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RLRL : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-10763603109415486,-10494513031680099),(-13598483966856393,-10878787173485114),(-12916323731298583,-10326924001482476),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR02RLRL : EfficientHigh.check ruleR02RLRL boxR02RLRL = true := by decide +kernel

theorem areaR02RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRL boxR02RLRL).symm.trans geometryR02RLRL) hit

def boxR02RLRR : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10494513031680099),(-13598483966856393,-10878787173485114),(-12916323731298583,-10326924001482476),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RLRRL : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10494513031680099),(-13598483966856393,-12238635570170754),(-12916323731298583,-10326924001482476),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RLRRLL : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10494513031680099),(-13598483966856393,-12238635570170754),(-12916323731298583,-10326924001482476),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR02RLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRLL : EfficientHigh.check ruleR02RLRRLL boxR02RLRRLL = true := by decide +kernel

theorem areaR02RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRLL boxR02RLRRLL).symm.trans geometryR02RLRRLL) hit

def boxR02RLRRLR : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10494513031680099),(-13598483966856393,-12238635570170754),(-12916323731298583,-10326924001482476),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR02RLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR02RLRRLR : EfficientHigh.check ruleR02RLRRLR boxR02RLRRLR = true := by decide +kernel

theorem areaR02RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRLR boxR02RLRRLR).symm.trans geometryR02RLRRLR) hit

theorem areaR02RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRRL 7 hit with left | right
  · exact areaR02RLRRLL p w left
  · exact areaR02RLRRLR p w right

def boxR02RLRRR : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10494513031680099),(-12238635570170754,-10878787173485114),(-12916323731298583,-10326924001482476),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RLRRRL : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10494513031680099),(-12238635570170754,-10878787173485114),(-12916323731298583,-10326924001482476),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR02RLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 10, 1, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRRL : EfficientHigh.check ruleR02RLRRRL boxR02RLRRRL = true := by decide +kernel

theorem areaR02RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRRL boxR02RLRRRL).symm.trans geometryR02RLRRRL) hit

def boxR02RLRRRR : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10494513031680099),(-12238635570170754,-10878787173485114),(-12916323731298583,-10326924001482476),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR02RLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR02RLRRRR : EfficientHigh.check ruleR02RLRRRR boxR02RLRRRR = true := by decide +kernel

theorem areaR02RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRRR boxR02RLRRRR).symm.trans geometryR02RLRRRR) hit

theorem areaR02RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRRR 7 hit with left | right
  · exact areaR02RLRRRL p w left
  · exact areaR02RLRRRR p w right

theorem areaR02RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRR 5 hit with left | right
  · exact areaR02RLRRL p w left
  · exact areaR02RLRRR p w right

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLR 2 hit with left | right
  · exact areaR02RLRL p w left
  · exact areaR02RLRR p w right

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 1 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(58362461454234633,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10494513031680099,-10225422953944712),(-13598483966856393,-10878787173485114),(-12916323731298583,-10326924001482476),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RRL : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10494513031680099,-10225422953944712),(-13598483966856393,-10878787173485114),(-12916323731298583,-10326924001482476),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RRLL : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-10494513031680099,-10225422953944712),(-13598483966856393,-10878787173485114),(-12916323731298583,-10326924001482476),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR02RRLL : EfficientHigh.check ruleR02RRLL boxR02RRLL = true := by decide +kernel

theorem areaR02RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLL boxR02RRLL).symm.trans geometryR02RRLL) hit

def boxR02RRLR : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10494513031680099,-10225422953944712),(-13598483966856393,-10878787173485114),(-12916323731298583,-10326924001482476),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR02RRLR : EfficientHigh.check ruleR02RRLR boxR02RRLR = true := by decide +kernel

theorem areaR02RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLR boxR02RRLR).symm.trans geometryR02RRLR) hit

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRL 2 hit with left | right
  · exact areaR02RRLL p w left
  · exact areaR02RRLR p w right

def boxR02RRR : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10494513031680099,-10225422953944712),(-13598483966856393,-10878787173485114),(-12916323731298583,-10326924001482476),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RRRL : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-10494513031680099,-10225422953944712),(-13598483966856393,-10878787173485114),(-12916323731298583,-10326924001482476),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR02RRRL : EfficientHigh.check ruleR02RRRL boxR02RRRL = true := by decide +kernel

theorem areaR02RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRL boxR02RRRL).symm.trans geometryR02RRRL) hit

def boxR02RRRR : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10494513031680099,-10225422953944712),(-13598483966856393,-10878787173485114),(-12916323731298583,-10326924001482476),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RRRRL : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10494513031680099,-10225422953944712),(-13598483966856393,-12238635570170754),(-12916323731298583,-10326924001482476),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RRRRLL : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10494513031680099,-10225422953944712),(-13598483966856393,-12238635570170754),(-12916323731298583,-10326924001482476),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR02RRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR02RRRRLL : EfficientHigh.check ruleR02RRRRLL boxR02RRRRLL = true := by decide +kernel

theorem areaR02RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRLL boxR02RRRRLL).symm.trans geometryR02RRRRLL) hit

def boxR02RRRRLR : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10494513031680099,-10225422953944712),(-13598483966856393,-12238635570170754),(-12916323731298583,-10326924001482476),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR02RRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR02RRRRLR : EfficientHigh.check ruleR02RRRRLR boxR02RRRRLR = true := by decide +kernel

theorem areaR02RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRLR boxR02RRRRLR).symm.trans geometryR02RRRRLR) hit

theorem areaR02RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRRL 7 hit with left | right
  · exact areaR02RRRRLL p w left
  · exact areaR02RRRRLR p w right

def boxR02RRRRR : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10494513031680099,-10225422953944712),(-12238635570170754,-10878787173485114),(-12916323731298583,-10326924001482476),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RRRRRL : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10494513031680099,-10225422953944712),(-12238635570170754,-10878787173485114),(-12916323731298583,-10326924001482476),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR02RRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 6, 10, 1, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR02RRRRRL : EfficientHigh.check ruleR02RRRRRL boxR02RRRRRL = true := by decide +kernel

theorem areaR02RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRRL boxR02RRRRRL).symm.trans geometryR02RRRRRL) hit

def boxR02RRRRRR : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10494513031680099,-10225422953944712),(-12238635570170754,-10878787173485114),(-12916323731298583,-10326924001482476),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR02RRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRRRR : EfficientHigh.check ruleR02RRRRRR boxR02RRRRRR = true := by decide +kernel

theorem areaR02RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRRR boxR02RRRRRR).symm.trans geometryR02RRRRRR) hit

theorem areaR02RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRRR 7 hit with left | right
  · exact areaR02RRRRRL p w left
  · exact areaR02RRRRRR p w right

theorem areaR02RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRR 5 hit with left | right
  · exact areaR02RRRRL p w left
  · exact areaR02RRRRR p w right

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRR 2 hit with left | right
  · exact areaR02RRRL p w left
  · exact areaR02RRRR p w right

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 1 hit with left | right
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

theorem source_R02 : stationaryView.lookup (0,8617,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,61310060517579817),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9341306539288831),(-16318180760227671,-13598483966856393),(-13588757993101123,-12916323731298583),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR03L : Box := [(58951981266903670,61310060517579817),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9341306539288831),(-16318180760227671,-13598483966856393),(-13588757993101123,-12916323731298583),(-2719696793371279,-1359848396685640),(-3229080932824647,-2690900777353873)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 4, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(58951981266903670,61310060517579817),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9341306539288831),(-16318180760227671,-13598483966856393),(-13588757993101123,-12916323731298583),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098)]

def boxR03RL : Box := [(58951981266903670,61310060517579817),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9341306539288831),(-16318180760227671,-13598483966856393),(-13588757993101123,-12916323731298583),(-2719696793371279,-1359848396685640),(-2690900777353873,-2421810699618486)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 4, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(58951981266903670,61310060517579817),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9341306539288831),(-16318180760227671,-13598483966856393),(-13588757993101123,-12916323731298583),(-2719696793371279,-1359848396685640),(-2421810699618486,-2152720621883098)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,0) (.branch (1,1) .done (.branch (0,3) .done (.branch (2,3) .done .done))) .done) .done)

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (0,8623,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,61310060517579817),(38908307636156421,42445426512170641),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9854957569173154),(-13598483966856393,-11774418391668253),(-13989081883114176,-12916323731298583),(-2719696793371279,-405071764884211),(-3229080932824647,-2152720621883098)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (0,8627,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(65436699206263074,66026219018932111),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-9951473672355376),(-17678029156913310,-16318180760227671),(-14102117189729592,-12916323731298583),(-1359848396685640,-1019886297514230),(-3135574675345389,-2152720621883098)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (0,8897,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(57772941641565597,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-10878787173485114,-8701803318537565),(-12916323731298583,-11839963420357035),(-13247596990672911,-10878787173485114),(-12916323731298583,-10694288027406641),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨18820843330660608,[5, 2, 10, 1, 7, 12, 0]⟩,.terminal⟩,⟨⟨33810054453175808,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨19426696254091520,[0, 5, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (0,8937,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-14583513078794718,-12916323731298583),(-18668237588567097,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (0,9363,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(58951981266903670,61310060517579817),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-13598483966856393,-11554872593577554),(-14051344688394528,-12916323731298583),(-17474575440867145,-16318180760227671),(-16496727949038610,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (0,9364,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16525748424461445,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16525748424461445,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨54314680094525440,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨147504823652608,[0, 2, 10, 1]⟩,.terminal⟩,⟨⟨12827550589933824,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨4767858529816064,[2, 10, 1, 12, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16525748424461445,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 10, 1, 11, 7, 4]⟩,(.cut 2 7 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (0,9544,6,0) = some boxR09 := by native_decide

def boxR10 : Box := [(62489100142917890,63668139768255964),(31834069884127981,35371188760142201),(7074237752028440,7958517471031995),(-14958332363542032,-13598483966856393),(-12916323731298583,-11244699959465353),(-16318180760227671,-13598483966856393),(-16536284685861671,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 6, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (0,9571,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11L : Box := [(56593902016227524,57772941641565597),(35371188760142201,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RL : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-10878787173485114,-5439393586742557),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 7]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit

def boxR11RR : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-11839963420357035,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RRL : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-10878787173485114,-5439393586742557),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit

def boxR11RRR : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RRRL : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RRRLL : Box := [(57772941641565597,58362461454234633),(35371188760142201,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RRRLL : EfficientHigh.check ruleR11RRRLL boxR11RRRLL = true := by decide +kernel

theorem areaR11RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRLL boxR11RRRLL).symm.trans geometryR11RRRLL) hit

def boxR11RRRLR : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RRRLRL : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RRRLRL : FullHigh.Rule := .corner [⟨⟨39215807751898880,[0, 5, 6, 10, 1, 7, 12]⟩,.terminal⟩,⟨⟨32841786286029056,[0, 2, 6, 10, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR11RRRLRL : EfficientHigh.check ruleR11RRRLRL boxR11RRRLRL = true := by decide +kernel

theorem areaR11RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRLRL boxR11RRRLRL).symm.trans geometryR11RRRLRL) hit

def boxR11RRRLRR : Box := [(58362461454234633,58951981266903670),(38908307636156421,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR11RRRLRR : EfficientHigh.check ruleR11RRRLRR boxR11RRRLRR = true := by decide +kernel

theorem areaR11RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRLRR boxR11RRRLRR).symm.trans geometryR11RRRLRR) hit

theorem areaR11RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRRLR 1 hit with left | right
  · exact areaR11RRRLRL p w left
  · exact areaR11RRRLRR p w right

theorem areaR11RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRRL 0 hit with left | right
  · exact areaR11RRRLL p w left
  · exact areaR11RRRLR p w right

def boxR11RRRR : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-8159090380113836,-5439393586742557),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR11RRRR : EfficientHigh.check ruleR11RRRR boxR11RRRR = true := by decide +kernel

theorem areaR11RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRR boxR11RRRR).symm.trans geometryR11RRRR) hit

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRR 5 hit with left | right
  · exact areaR11RRRL p w left
  · exact areaR11RRRR p w right

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 4 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 4 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (0,10022,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12L : Box := [(56593902016227524,57772941641565597),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RL : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-10878787173485114,-5439393586742557),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 7, 12]⟩,.terminal⟩] (.branch (1,0) (.branch (2,3) .done (.branch (2,1) (.branch (0,0) .done .done) .done)) .done)

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RRL : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-10878787173485114,-5439393586742557),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RRLL : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-10878787173485114,-8159090380113836),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RRLLL : Box := [(57772941641565597,58362461454234633),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-10878787173485114,-8159090380113836),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RRLLL : EfficientHigh.check ruleR12RRLLL boxR12RRLLL = true := by decide +kernel

theorem areaR12RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLL boxR12RRLLL).symm.trans geometryR12RRLLL) hit

def boxR12RRLLR : Box := [(58362461454234633,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-10878787173485114,-8159090380113836),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RRLLRL : Box := [(58362461454234633,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11570873342621648),(-10878787173485114,-8159090380113836),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RRLLRLL : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11570873342621648),(-10878787173485114,-8159090380113836),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RRLLRLLL : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-11839963420357035,-11570873342621648),(-10878787173485114,-8159090380113836),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RRLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12RRLLRLLL : EfficientHigh.check ruleR12RRLLRLLL boxR12RRLLRLLL = true := by decide +kernel

theorem areaR12RRLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRLLL boxR12RRLLRLLL).symm.trans geometryR12RRLLRLLL) hit

def boxR12RRLLRLLR : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11570873342621648),(-10878787173485114,-8159090380113836),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RRLLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RRLLRLLR : EfficientHigh.check ruleR12RRLLRLLR boxR12RRLLRLLR = true := by decide +kernel

theorem areaR12RRLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRLLR boxR12RRLLRLLR).symm.trans geometryR12RRLLRLLR) hit

theorem areaR12RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLLRLL 2 hit with left | right
  · exact areaR12RRLLRLLL p w left
  · exact areaR12RRLLRLLR p w right

def boxR12RRLLRLR : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11570873342621648),(-10878787173485114,-8159090380113836),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RRLLRLRL : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-11839963420357035,-11570873342621648),(-10878787173485114,-8159090380113836),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RRLLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR12RRLLRLRL : EfficientHigh.check ruleR12RRLLRLRL boxR12RRLLRLRL = true := by decide +kernel

theorem areaR12RRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRLRL boxR12RRLLRLRL).symm.trans geometryR12RRLLRLRL) hit

def boxR12RRLLRLRR : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11570873342621648),(-10878787173485114,-8159090380113836),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RRLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RRLLRLRR : EfficientHigh.check ruleR12RRLLRLRR boxR12RRLLRLRR = true := by decide +kernel

theorem areaR12RRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRLRR boxR12RRLLRLRR).symm.trans geometryR12RRLLRLRR) hit

theorem areaR12RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLLRLR 2 hit with left | right
  · exact areaR12RRLLRLRL p w left
  · exact areaR12RRLLRLRR p w right

theorem areaR12RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLLRL 1 hit with left | right
  · exact areaR12RRLLRLL p w left
  · exact areaR12RRLLRLR p w right

def boxR12RRLLRR : Box := [(58362461454234633,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11570873342621648,-11301783264886261),(-10878787173485114,-8159090380113836),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RRLLRRL : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11570873342621648,-11301783264886261),(-10878787173485114,-8159090380113836),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12RRLLRRL : EfficientHigh.check ruleR12RRLLRRL boxR12RRLLRRL = true := by decide +kernel

theorem areaR12RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRRL boxR12RRLLRRL).symm.trans geometryR12RRLLRRL) hit

def boxR12RRLLRRR : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11570873342621648,-11301783264886261),(-10878787173485114,-8159090380113836),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RRLLRRRL : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-11570873342621648,-11301783264886261),(-10878787173485114,-8159090380113836),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RRLLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR12RRLLRRRL : EfficientHigh.check ruleR12RRLLRRRL boxR12RRLLRRRL = true := by decide +kernel

theorem areaR12RRLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRRRL boxR12RRLLRRRL).symm.trans geometryR12RRLLRRRL) hit

def boxR12RRLLRRRR : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-11570873342621648,-11301783264886261),(-10878787173485114,-8159090380113836),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RRLLRRRRL : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-11570873342621648,-11301783264886261),(-10878787173485114,-8159090380113836),(-12916323731298583,-11374378408575711),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RRLLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 1, 11, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RRLLRRRRL : EfficientHigh.check ruleR12RRLLRRRRL boxR12RRLLRRRRL = true := by decide +kernel

theorem areaR12RRLLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRRRRL boxR12RRLLRRRRL).symm.trans geometryR12RRLLRRRRL) hit

def boxR12RRLLRRRRR : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-11570873342621648,-11301783264886261),(-10878787173485114,-8159090380113836),(-11374378408575711,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RRLLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RRLLRRRRR : EfficientHigh.check ruleR12RRLLRRRRR boxR12RRLLRRRRR = true := by decide +kernel

theorem areaR12RRLLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRRRRR boxR12RRLLRRRRR).symm.trans geometryR12RRLLRRRRR) hit

theorem areaR12RRLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLLRRRR 6 hit with left | right
  · exact areaR12RRLLRRRRL p w left
  · exact areaR12RRLLRRRRR p w right

theorem areaR12RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLLRRR 2 hit with left | right
  · exact areaR12RRLLRRRL p w left
  · exact areaR12RRLLRRRR p w right

theorem areaR12RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLLRR 1 hit with left | right
  · exact areaR12RRLLRRL p w left
  · exact areaR12RRLLRRR p w right

theorem areaR12RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLLR 4 hit with left | right
  · exact areaR12RRLLRL p w left
  · exact areaR12RRLLRR p w right

theorem areaR12RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLL 0 hit with left | right
  · exact areaR12RRLLL p w left
  · exact areaR12RRLLR p w right

def boxR12RRLR : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-8159090380113836,-5439393586742557),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR12RRLR : EfficientHigh.check ruleR12RRLR boxR12RRLR = true := by decide +kernel

theorem areaR12RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLR boxR12RRLR).symm.trans geometryR12RRLR) hit

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRL 5 hit with left | right
  · exact areaR12RRLL p w left
  · exact areaR12RRLR p w right

def boxR12RRR : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RRRL : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12RRRL : EfficientHigh.check ruleR12RRRL boxR12RRRL = true := by decide +kernel

theorem areaR12RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRL boxR12RRRL).symm.trans geometryR12RRRL) hit

def boxR12RRRR : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-8159090380113836,-5439393586742557),(-12916323731298583,-9832433085852838),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR12RRRR : EfficientHigh.check ruleR12RRRR boxR12RRRR = true := by decide +kernel

theorem areaR12RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRR boxR12RRRR).symm.trans geometryR12RRRR) hit

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRR 5 hit with left | right
  · exact areaR12RRRL p w left
  · exact areaR12RRRR p w right

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 4 hit with left | right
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

theorem source_R12 : stationaryView.lookup (0,10048,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13L : Box := [(56593902016227524,57772941641565597),(35371188760142201,42445426512170641),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RL : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-10878787173485114,-5439393586742557),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRL : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-10878787173485114,-5439393586742557),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRLL : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRLLL : Box := [(57772941641565597,58362461454234633),(35371188760142201,42445426512170641),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRLLL : EfficientHigh.check ruleR13RRLLL boxR13RRLLL = true := by decide +kernel

theorem areaR13RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLL boxR13RRLLL).symm.trans geometryR13RRLLL) hit

def boxR13RRLLR : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 12]⟩,.terminal⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)) .done)

theorem geometryR13RRLLR : EfficientHigh.check ruleR13RRLLR boxR13RRLLR = true := by decide +kernel

theorem areaR13RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLR boxR13RRLLR).symm.trans geometryR13RRLLR) hit

theorem areaR13RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLL 0 hit with left | right
  · exact areaR13RRLLL p w left
  · exact areaR13RRLLR p w right

def boxR13RRLR : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-8159090380113836,-5439393586742557),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RRLR : EfficientHigh.check ruleR13RRLR boxR13RRLR = true := by decide +kernel

theorem areaR13RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLR boxR13RRLR).symm.trans geometryR13RRLR) hit

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRL 5 hit with left | right
  · exact areaR13RRLL p w left
  · exact areaR13RRLR p w right

def boxR13RRR : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRRL : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRRLL : Box := [(57772941641565597,58362461454234633),(35371188760142201,42445426512170641),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRRLL : EfficientHigh.check ruleR13RRRLL boxR13RRRLL = true := by decide +kernel

theorem areaR13RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLL boxR13RRRLL).symm.trans geometryR13RRRLL) hit

def boxR13RRRLR : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRRLRL : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRRLRLL : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13RRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 12]⟩,.terminal⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done)) .done)

theorem geometryR13RRRLRLL : EfficientHigh.check ruleR13RRRLRLL boxR13RRRLRLL = true := by decide +kernel

theorem areaR13RRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLRLL boxR13RRRLRLL).symm.trans geometryR13RRRLRLL) hit

def boxR13RRRLRLR : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRRLRLRL : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR13RRRLRLRLL : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR13RRRLRLRLLL : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-10543266118942249),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR13RRRLRLRLLLL : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-11729794925120416),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR13RRRLRLRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 1, 11, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRLRLRLLLL : EfficientHigh.check ruleR13RRRLRLRLLLL boxR13RRRLRLRLLLL = true := by decide +kernel

theorem areaR13RRRLRLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRLRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLRLRLLLL boxR13RRRLRLRLLLL).symm.trans geometryR13RRRLRLRLLLL) hit

def boxR13RRRLRLRLLLR : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-11729794925120416,-10543266118942249),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR13RRRLRLRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RRRLRLRLLLR : EfficientHigh.check ruleR13RRRLRLRLLLR boxR13RRRLRLRLLLR = true := by decide +kernel

theorem areaR13RRRLRLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRLRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLRLRLLLR boxR13RRRLRLRLLLR).symm.trans geometryR13RRRLRLRLLLR) hit

theorem areaR13RRRLRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLRLRLLL 6 hit with left | right
  · exact areaR13RRRLRLRLLLL p w left
  · exact areaR13RRRLRLRLLLR p w right

def boxR13RRRLRLRLLR : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-9518938776799475,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR13RRRLRLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRLRLRLLR : EfficientHigh.check ruleR13RRRLRLRLLR boxR13RRRLRLRLLR = true := by decide +kernel

theorem areaR13RRRLRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLRLRLLR boxR13RRRLRLRLLR).symm.trans geometryR13RRRLRLRLLR) hit

theorem areaR13RRRLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLRLRLL 5 hit with left | right
  · exact areaR13RRRLRLRLLL p w left
  · exact areaR13RRRLRLRLLR p w right

def boxR13RRRLRLRLR : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR13RRRLRLRLRL : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-10543266118942249),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR13RRRLRLRLRLL : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-11729794925120416),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR13RRRLRLRLRLLL : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-11729794925120416),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR13RRRLRLRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR13RRRLRLRLRLLL : EfficientHigh.check ruleR13RRRLRLRLRLLL boxR13RRRLRLRLRLLL = true := by decide +kernel

theorem areaR13RRRLRLRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRLRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLRLRLRLLL boxR13RRRLRLRLRLLL).symm.trans geometryR13RRRLRLRLRLLL) hit

def boxR13RRRLRLRLRLLR : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-11729794925120416),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR13RRRLRLRLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRLRLRLRLLR : EfficientHigh.check ruleR13RRRLRLRLRLLR boxR13RRRLRLRLRLLR = true := by decide +kernel

theorem areaR13RRRLRLRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRLRLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLRLRLRLLR boxR13RRRLRLRLRLLR).symm.trans geometryR13RRRLRLRLRLLR) hit

theorem areaR13RRRLRLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRLRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLRLRLRLL 8 hit with left | right
  · exact areaR13RRRLRLRLRLLL p w left
  · exact areaR13RRRLRLRLRLLR p w right

def boxR13RRRLRLRLRLR : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-11729794925120416,-10543266118942249),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR13RRRLRLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRLRLRLRLR : EfficientHigh.check ruleR13RRRLRLRLRLR boxR13RRRLRLRLRLR = true := by decide +kernel

theorem areaR13RRRLRLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLRLRLRLR boxR13RRRLRLRLRLR).symm.trans geometryR13RRRLRLRLRLR) hit

theorem areaR13RRRLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLRLRLRL 6 hit with left | right
  · exact areaR13RRRLRLRLRLL p w left
  · exact areaR13RRRLRLRLRLR p w right

def boxR13RRRLRLRLRR : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-11301783264886261,-10763603109415486),(-9518938776799475,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR13RRRLRLRLRRL : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-11301783264886261,-10763603109415486),(-9518938776799475,-8159090380113836),(-12916323731298583,-11729794925120416),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR13RRRLRLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 1, 11, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRLRLRLRRL : EfficientHigh.check ruleR13RRRLRLRLRRL boxR13RRRLRLRLRRL = true := by decide +kernel

theorem areaR13RRRLRLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLRLRLRRL boxR13RRRLRLRLRRL).symm.trans geometryR13RRRLRLRLRRL) hit

def boxR13RRRLRLRLRRR : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-11301783264886261,-10763603109415486),(-9518938776799475,-8159090380113836),(-11729794925120416,-10543266118942249),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR13RRRLRLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RRRLRLRLRRR : EfficientHigh.check ruleR13RRRLRLRLRRR boxR13RRRLRLRLRRR = true := by decide +kernel

theorem areaR13RRRLRLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLRLRLRRR boxR13RRRLRLRLRRR).symm.trans geometryR13RRRLRLRLRRR) hit

theorem areaR13RRRLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLRLRLRR 6 hit with left | right
  · exact areaR13RRRLRLRLRRL p w left
  · exact areaR13RRRLRLRLRRR p w right

theorem areaR13RRRLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLRLRLR 5 hit with left | right
  · exact areaR13RRRLRLRLRL p w left
  · exact areaR13RRRLRLRLRR p w right

theorem areaR13RRRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLRLRL 3 hit with left | right
  · exact areaR13RRRLRLRLL p w left
  · exact areaR13RRRLRLRLR p w right

def boxR13RRRLRLRR : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-1359848396685640,0),(-2152720621883098,0)]

def boxR13RRRLRLRRL : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR13RRRLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR13RRRLRLRRL : EfficientHigh.check ruleR13RRRLRLRRL boxR13RRRLRLRRL = true := by decide +kernel

theorem areaR13RRRLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLRLRRL boxR13RRRLRLRRL).symm.trans geometryR13RRRLRLRRL) hit

def boxR13RRRLRLRRR : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR13RRRLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRLRLRRR : EfficientHigh.check ruleR13RRRLRLRRR boxR13RRRLRLRRR = true := by decide +kernel

theorem areaR13RRRLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLRLRRR boxR13RRRLRLRRR).symm.trans geometryR13RRRLRLRRR) hit

theorem areaR13RRRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLRLRR 3 hit with left | right
  · exact areaR13RRRLRLRRL p w left
  · exact areaR13RRRLRLRRR p w right

theorem areaR13RRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLRLR 7 hit with left | right
  · exact areaR13RRRLRLRL p w left
  · exact areaR13RRRLRLRR p w right

theorem areaR13RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLRL 2 hit with left | right
  · exact areaR13RRRLRLL p w left
  · exact areaR13RRRLRLR p w right

def boxR13RRRLRR : Box := [(58362461454234633,58951981266903670),(38908307636156421,42445426512170641),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRRLRRL : Box := [(58362461454234633,58951981266903670),(38908307636156421,42445426512170641),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13RRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR13RRRLRRL : EfficientHigh.check ruleR13RRRLRRL boxR13RRRLRRL = true := by decide +kernel

theorem areaR13RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLRRL boxR13RRRLRRL).symm.trans geometryR13RRRLRRL) hit

def boxR13RRRLRRR : Box := [(58362461454234633,58951981266903670),(38908307636156421,42445426512170641),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRRLRRRL : Box := [(58362461454234633,58951981266903670),(38908307636156421,42445426512170641),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR13RRRLRRRLL : Box := [(58362461454234633,58951981266903670),(38908307636156421,42445426512170641),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR13RRRLRRRLLL : Box := [(58362461454234633,58951981266903670),(38908307636156421,42445426512170641),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-10543266118942249),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR13RRRLRRRLLL : FullHigh.Rule := .corner [⟨⟨33690469341303296,[2, 1, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨22899696494427136,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨15467428202197504,[0, 2, 1, 7, 12]⟩,.terminal⟩] (.branch (1,1) (.branch (2,1) (.branch (0,1) .done (.branch (1,3) (.branch (1,0) .done .done) .done)) .done) .done)

theorem geometryR13RRRLRRRLLL : EfficientHigh.check ruleR13RRRLRRRLLL boxR13RRRLRRRLLL = true := by decide +kernel

theorem areaR13RRRLRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLRRRLLL boxR13RRRLRRRLLL).symm.trans geometryR13RRRLRRRLLL) hit

def boxR13RRRLRRRLLR : Box := [(58362461454234633,58951981266903670),(38908307636156421,42445426512170641),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-9518938776799475,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR13RRRLRRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR13RRRLRRRLLR : EfficientHigh.check ruleR13RRRLRRRLLR boxR13RRRLRRRLLR = true := by decide +kernel

theorem areaR13RRRLRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLRRRLLR boxR13RRRLRRRLLR).symm.trans geometryR13RRRLRRRLLR) hit

theorem areaR13RRRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLRRRLL 5 hit with left | right
  · exact areaR13RRRLRRRLLL p w left
  · exact areaR13RRRLRRRLLR p w right

def boxR13RRRLRRRLR : Box := [(58362461454234633,58951981266903670),(38908307636156421,42445426512170641),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR13RRRLRRRLRL : Box := [(58362461454234633,58951981266903670),(38908307636156421,42445426512170641),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-10543266118942249),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR13RRRLRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR13RRRLRRRLRL : EfficientHigh.check ruleR13RRRLRRRLRL boxR13RRRLRRRLRL = true := by decide +kernel

theorem areaR13RRRLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLRRRLRL boxR13RRRLRRRLRL).symm.trans geometryR13RRRLRRRLRL) hit

def boxR13RRRLRRRLRR : Box := [(58362461454234633,58951981266903670),(38908307636156421,42445426512170641),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-11301783264886261,-10763603109415486),(-9518938776799475,-8159090380113836),(-12916323731298583,-10543266118942249),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR13RRRLRRRLRR : FullHigh.Rule := .corner [⟨⟨36405138337699840,[2, 1, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨22899696494427136,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12752759205800960,[0, 2, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR13RRRLRRRLRR : EfficientHigh.check ruleR13RRRLRRRLRR boxR13RRRLRRRLRR = true := by decide +kernel

theorem areaR13RRRLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLRRRLRR boxR13RRRLRRRLRR).symm.trans geometryR13RRRLRRRLRR) hit

theorem areaR13RRRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLRRRLR 5 hit with left | right
  · exact areaR13RRRLRRRLRL p w left
  · exact areaR13RRRLRRRLRR p w right

theorem areaR13RRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLRRRL 3 hit with left | right
  · exact areaR13RRRLRRRLL p w left
  · exact areaR13RRRLRRRLR p w right

def boxR13RRRLRRRR : Box := [(58362461454234633,58951981266903670),(38908307636156421,42445426512170641),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10543266118942249),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR13RRRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRLRRRR : EfficientHigh.check ruleR13RRRLRRRR boxR13RRRLRRRR = true := by decide +kernel

theorem areaR13RRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLRRRR boxR13RRRLRRRR).symm.trans geometryR13RRRLRRRR) hit

theorem areaR13RRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLRRR 7 hit with left | right
  · exact areaR13RRRLRRRL p w left
  · exact areaR13RRRLRRRR p w right

theorem areaR13RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLRR 2 hit with left | right
  · exact areaR13RRRLRRL p w left
  · exact areaR13RRRLRRR p w right

theorem areaR13RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLR 1 hit with left | right
  · exact areaR13RRRLRL p w left
  · exact areaR13RRRLRR p w right

theorem areaR13RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRL 0 hit with left | right
  · exact areaR13RRRLL p w left
  · exact areaR13RRRLR p w right

def boxR13RRRR : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-8159090380113836,-5439393586742557),(-12916323731298583,-10543266118942249),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRR : EfficientHigh.check ruleR13RRRR boxR13RRRR = true := by decide +kernel

theorem areaR13RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRR boxR13RRRR).symm.trans geometryR13RRRR) hit

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRR 5 hit with left | right
  · exact areaR13RRRL p w left
  · exact areaR13RRRR p w right

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 4 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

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

theorem source_R13 : stationaryView.lookup (0,10048,6,0) = some boxR13 := by native_decide

def boxR14 : Box := [(58951981266903670,61310060517579817),(14148475504056880,21222713256085320),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR14L : Box := [(58951981266903670,60131020892241743),(14148475504056880,21222713256085320),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨37518716834441472,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨31023151203314944,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨3515726000171520,[0, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(60131020892241743,61310060517579817),(14148475504056880,21222713256085320),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR14RL : Box := [(60131020892241743,61310060517579817),(14148475504056880,21222713256085320),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2719696793371279,-2039772595028460),(-2152720621883098,0)]

def boxR14RLL : Box := [(60131020892241743,60720540704910780),(14148475504056880,21222713256085320),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2719696793371279,-2039772595028460),(-2152720621883098,0)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨37518716834441472,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨31023151203314944,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨3515726000171520,[0, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit

def boxR14RLR : Box := [(60720540704910780,61310060517579817),(14148475504056880,21222713256085320),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2719696793371279,-2039772595028460),(-2152720621883098,0)]

def boxR14RLRL : Box := [(60720540704910780,61310060517579817),(14148475504056880,17685594380071100),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2719696793371279,-2039772595028460),(-2152720621883098,0)]

def boxR14RLRLL : Box := [(60720540704910780,61310060517579817),(14148475504056880,17685594380071100),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2719696793371279,-2379734694199870),(-2152720621883098,0)]

def boxR14RLRLLL : Box := [(60720540704910780,61310060517579817),(14148475504056880,17685594380071100),(0,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2719696793371279,-2379734694199870),(-2152720621883098,0)]

def ruleR14RLRLLL : FullHigh.Rule := .corner [⟨⟨37518716834441472,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨31023151203314944,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨3515726000171520,[0, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR14RLRLLL : EfficientHigh.check ruleR14RLRLLL boxR14RLRLLL = true := by decide +kernel

theorem areaR14RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRLLL boxR14RLRLLL).symm.trans geometryR14RLRLLL) hit

def boxR14RLRLLR : Box := [(60720540704910780,61310060517579817),(14148475504056880,17685594380071100),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2719696793371279,-2379734694199870),(-2152720621883098,0)]

def boxR14RLRLLRL : Box := [(60720540704910780,61310060517579817),(14148475504056880,17685594380071100),(0,7074237752028440),(-20397725950284588,-19717801751941769),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2719696793371279,-2379734694199870),(-2152720621883098,0)]

def ruleR14RLRLLRL : FullHigh.Rule := .corner [⟨⟨37518716834441472,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨31023151203314944,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨3515726000171520,[0, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR14RLRLLRL : EfficientHigh.check ruleR14RLRLLRL boxR14RLRLLRL = true := by decide +kernel

theorem areaR14RLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRLLRL boxR14RLRLLRL).symm.trans geometryR14RLRLLRL) hit

def boxR14RLRLLRR : Box := [(60720540704910780,61310060517579817),(14148475504056880,17685594380071100),(0,7074237752028440),(-19717801751941769,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2719696793371279,-2379734694199870),(-2152720621883098,0)]

def ruleR14RLRLLRR : FullHigh.Rule := .corner [⟨⟨25452574404881152,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨30920847527282432,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨3532743444592640,[0, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨12151428661171712,[0, 5, 2, 10, 1, 7, 4]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR14RLRLLRR : EfficientHigh.check ruleR14RLRLLRR boxR14RLRLLRR = true := by decide +kernel

theorem areaR14RLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRLLRR boxR14RLRLLRR).symm.trans geometryR14RLRLLRR) hit

theorem areaR14RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRLLR 3 hit with left | right
  · exact areaR14RLRLLRL p w left
  · exact areaR14RLRLLRR p w right

theorem areaR14RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRLL 3 hit with left | right
  · exact areaR14RLRLLL p w left
  · exact areaR14RLRLLR p w right

def boxR14RLRLR : Box := [(60720540704910780,61310060517579817),(14148475504056880,17685594380071100),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2379734694199870,-2039772595028460),(-2152720621883098,0)]

def ruleR14RLRLR : FullHigh.Rule := .corner [⟨⟨37518716834441472,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨31023151203314944,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨3515726000171520,[0, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR14RLRLR : EfficientHigh.check ruleR14RLRLR boxR14RLRLR = true := by decide +kernel

theorem areaR14RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRLR boxR14RLRLR).symm.trans geometryR14RLRLR) hit

theorem areaR14RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRL 7 hit with left | right
  · exact areaR14RLRLL p w left
  · exact areaR14RLRLR p w right

def boxR14RLRR : Box := [(60720540704910780,61310060517579817),(17685594380071100,21222713256085320),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2719696793371279,-2039772595028460),(-2152720621883098,0)]

def boxR14RLRRL : Box := [(60720540704910780,61310060517579817),(17685594380071100,21222713256085320),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2719696793371279,-2379734694199870),(-2152720621883098,0)]

def boxR14RLRRLL : Box := [(60720540704910780,61310060517579817),(17685594380071100,21222713256085320),(0,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2719696793371279,-2379734694199870),(-2152720621883098,0)]

def ruleR14RLRRLL : FullHigh.Rule := .corner [⟨⟨37518716834441472,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨31023151203314944,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨3515726000171520,[0, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR14RLRRLL : EfficientHigh.check ruleR14RLRRLL boxR14RLRRLL = true := by decide +kernel

theorem areaR14RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRRLL boxR14RLRRLL).symm.trans geometryR14RLRRLL) hit

def boxR14RLRRLR : Box := [(60720540704910780,61310060517579817),(17685594380071100,21222713256085320),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2719696793371279,-2379734694199870),(-2152720621883098,0)]

def boxR14RLRRLRL : Box := [(60720540704910780,61310060517579817),(17685594380071100,21222713256085320),(0,7074237752028440),(-20397725950284588,-19717801751941769),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2719696793371279,-2379734694199870),(-2152720621883098,0)]

def ruleR14RLRRLRL : FullHigh.Rule := .corner [⟨⟨37518716834441472,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨31023151203314944,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨3515726000171520,[0, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR14RLRRLRL : EfficientHigh.check ruleR14RLRRLRL boxR14RLRRLRL = true := by decide +kernel

theorem areaR14RLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRRLRL boxR14RLRRLRL).symm.trans geometryR14RLRRLRL) hit

def boxR14RLRRLRR : Box := [(60720540704910780,61310060517579817),(17685594380071100,21222713256085320),(0,7074237752028440),(-19717801751941769,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2719696793371279,-2379734694199870),(-2152720621883098,0)]

def boxR14RLRRLRRL : Box := [(60720540704910780,61310060517579817),(17685594380071100,21222713256085320),(0,3537118876014220),(-19717801751941769,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2719696793371279,-2379734694199870),(-2152720621883098,0)]

def boxR14RLRRLRRLL : Box := [(60720540704910780,61310060517579817),(17685594380071100,21222713256085320),(0,3537118876014220),(-19717801751941769,-19377839652770359),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2719696793371279,-2379734694199870),(-2152720621883098,0)]

def ruleR14RLRRLRRLL : FullHigh.Rule := .corner [⟨⟨37435810230018560,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨30744325070330368,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨3877458737579008,[0, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR14RLRRLRRLL : EfficientHigh.check ruleR14RLRRLRRLL boxR14RLRRLRRLL = true := by decide +kernel

theorem areaR14RLRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRRLRRLL boxR14RLRRLRRLL).symm.trans geometryR14RLRRLRRLL) hit

def boxR14RLRRLRRLR : Box := [(60720540704910780,61310060517579817),(17685594380071100,21222713256085320),(0,3537118876014220),(-19377839652770359,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2719696793371279,-2379734694199870),(-2152720621883098,0)]

def ruleR14RLRRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 7, 12, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (0,1) .done .done)) .done)

theorem geometryR14RLRRLRRLR : EfficientHigh.check ruleR14RLRRLRRLR boxR14RLRRLRRLR = true := by decide +kernel

theorem areaR14RLRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRRLRRLR boxR14RLRRLRRLR).symm.trans geometryR14RLRRLRRLR) hit

theorem areaR14RLRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRRLRRL 3 hit with left | right
  · exact areaR14RLRRLRRLL p w left
  · exact areaR14RLRRLRRLR p w right

def boxR14RLRRLRRR : Box := [(60720540704910780,61310060517579817),(17685594380071100,21222713256085320),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2719696793371279,-2379734694199870),(-2152720621883098,0)]

def ruleR14RLRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 11, 7, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RLRRLRRR : EfficientHigh.check ruleR14RLRRLRRR boxR14RLRRLRRR = true := by decide +kernel

theorem areaR14RLRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRRLRRR boxR14RLRRLRRR).symm.trans geometryR14RLRRLRRR) hit

theorem areaR14RLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRRLRR 2 hit with left | right
  · exact areaR14RLRRLRRL p w left
  · exact areaR14RLRRLRRR p w right

theorem areaR14RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRRLR 3 hit with left | right
  · exact areaR14RLRRLRL p w left
  · exact areaR14RLRRLRR p w right

theorem areaR14RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRRL 3 hit with left | right
  · exact areaR14RLRRLL p w left
  · exact areaR14RLRRLR p w right

def boxR14RLRRR : Box := [(60720540704910780,61310060517579817),(17685594380071100,21222713256085320),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2379734694199870,-2039772595028460),(-2152720621883098,0)]

def ruleR14RLRRR : FullHigh.Rule := .corner [⟨⟨37518716834441472,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨31023151203314944,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨3515726000171520,[0, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR14RLRRR : EfficientHigh.check ruleR14RLRRR boxR14RLRRR = true := by decide +kernel

theorem areaR14RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRRR boxR14RLRRR).symm.trans geometryR14RLRRR) hit

theorem areaR14RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRR 7 hit with left | right
  · exact areaR14RLRRL p w left
  · exact areaR14RLRRR p w right

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLR 1 hit with left | right
  · exact areaR14RLRL p w left
  · exact areaR14RLRR p w right

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 0 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(60131020892241743,61310060517579817),(14148475504056880,21222713256085320),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨37518716834441472,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨31023151203314944,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨3515726000171520,[0, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (0,10065,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-10878787173485114,-8159090380113836),(-12916323731298583,-10889501417142612),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15L : Box := [(57772941641565597,58362461454234633),(35371188760142201,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-10878787173485114,-8159090380113836),(-12916323731298583,-10889501417142612),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-10878787173485114,-8159090380113836),(-12916323731298583,-10889501417142612),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15RL : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10494513031680099),(-10878787173485114,-8159090380113836),(-12916323731298583,-10889501417142612),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15RLL : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10494513031680099),(-10878787173485114,-8159090380113836),(-12916323731298583,-10889501417142612),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15RLLL : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-10763603109415486,-10494513031680099),(-10878787173485114,-8159090380113836),(-12916323731298583,-10889501417142612),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RLLL : EfficientHigh.check ruleR15RLLL boxR15RLLL = true := by decide +kernel

theorem areaR15RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLLL boxR15RLLL).symm.trans geometryR15RLLL) hit

def boxR15RLLR : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10494513031680099),(-10878787173485114,-8159090380113836),(-12916323731298583,-10889501417142612),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR15RLLR : EfficientHigh.check ruleR15RLLR boxR15RLLR = true := by decide +kernel

theorem areaR15RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLLR boxR15RLLR).symm.trans geometryR15RLLR) hit

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLL 2 hit with left | right
  · exact areaR15RLLL p w left
  · exact areaR15RLLR p w right

def boxR15RLR : Box := [(58362461454234633,58951981266903670),(38908307636156421,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10494513031680099),(-10878787173485114,-8159090380113836),(-12916323731298583,-10889501417142612),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,0) .done (.branch (2,3) .done (.branch (2,1) (.branch (1,3) (.branch (1,1) .done .done) .done) .done))) .done)

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 1 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10494513031680099,-10225422953944712),(-10878787173485114,-8159090380113836),(-12916323731298583,-10889501417142612),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15RRL : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10494513031680099,-10225422953944712),(-10878787173485114,-8159090380113836),(-12916323731298583,-10889501417142612),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15RRLL : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-10494513031680099,-10225422953944712),(-10878787173485114,-8159090380113836),(-12916323731298583,-10889501417142612),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RRLL : EfficientHigh.check ruleR15RRLL boxR15RRLL = true := by decide +kernel

theorem areaR15RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLL boxR15RRLL).symm.trans geometryR15RRLL) hit

def boxR15RRLR : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-10494513031680099,-10225422953944712),(-10878787173485114,-8159090380113836),(-12916323731298583,-10889501417142612),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR15RRLR : EfficientHigh.check ruleR15RRLR boxR15RRLR = true := by decide +kernel

theorem areaR15RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLR boxR15RRLR).symm.trans geometryR15RRLR) hit

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRL 2 hit with left | right
  · exact areaR15RRLL p w left
  · exact areaR15RRLR p w right

def boxR15RRR : Box := [(58362461454234633,58951981266903670),(38908307636156421,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10494513031680099,-10225422953944712),(-10878787173485114,-8159090380113836),(-12916323731298583,-10889501417142612),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15RRRL : Box := [(58362461454234633,58951981266903670),(38908307636156421,42445426512170641),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-10494513031680099,-10225422953944712),(-10878787173485114,-8159090380113836),(-12916323731298583,-10889501417142612),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RRRL : EfficientHigh.check ruleR15RRRL boxR15RRRL = true := by decide +kernel

theorem areaR15RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRL boxR15RRRL).symm.trans geometryR15RRRL) hit

def boxR15RRRR : Box := [(58362461454234633,58951981266903670),(38908307636156421,42445426512170641),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-10494513031680099,-10225422953944712),(-10878787173485114,-8159090380113836),(-12916323731298583,-10889501417142612),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR15RRRR : EfficientHigh.check ruleR15RRRR boxR15RRRR = true := by decide +kernel

theorem areaR15RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRR boxR15RRRR).symm.trans geometryR15RRRR) hit

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRR 2 hit with left | right
  · exact areaR15RRRL p w left
  · exact areaR15RRRR p w right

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

theorem source_R15 : stationaryView.lookup (0,10104,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0000B006
