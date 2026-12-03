import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0000B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12888469147747282,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10995039131098383),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00L : Box := [(56593902016227524,57772941641565597),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12888469147747282,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10995039131098383),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12888469147747282,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10995039131098383),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00RL : Box := [(57772941641565597,58362461454234633),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12888469147747282,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10995039131098383),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(58362461454234633,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12888469147747282,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10995039131098383),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00RRL : Box := [(58362461454234633,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12888469147747282,-11826036128581384),(-19037877553598949,-16318180760227671),(-12916323731298583,-10995039131098383),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 7, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit

def boxR00RRR : Box := [(58362461454234633,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11826036128581384,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10995039131098383),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00RRRL : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11826036128581384,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10995039131098383),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00RRRLL : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11826036128581384,-11294819618998435),(-19037877553598949,-16318180760227671),(-12916323731298583,-10995039131098383),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 7, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRLL : EfficientHigh.check ruleR00RRRLL boxR00RRRLL = true := by decide +kernel

theorem areaR00RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLL boxR00RRRLL).symm.trans geometryR00RRRLL) hit

def boxR00RRRLR : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11294819618998435,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10995039131098383),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00RRRLRL : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11294819618998435,-11029211364206961),(-19037877553598949,-16318180760227671),(-12916323731298583,-10995039131098383),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 7, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRLRL : EfficientHigh.check ruleR00RRRLRL boxR00RRRLRL = true := by decide +kernel

theorem areaR00RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLRL boxR00RRRLRL).symm.trans geometryR00RRRLRL) hit

def boxR00RRRLRR : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11029211364206961,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10995039131098383),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00RRRLRRL : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-11029211364206961,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10995039131098383),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00RRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 1, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRLRRL : EfficientHigh.check ruleR00RRRLRRL boxR00RRRLRRL = true := by decide +kernel

theorem areaR00RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLRRL boxR00RRRLRRL).symm.trans geometryR00RRRLRRL) hit

def boxR00RRRLRRR : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-11029211364206961,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10995039131098383),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00RRRLRRRL : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-11029211364206961,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10995039131098383),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00RRRLRRRLL : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-11029211364206961,-10763603109415486),(-19037877553598949,-17678029156913310),(-12916323731298583,-10995039131098383),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00RRRLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRLRRRLL : EfficientHigh.check ruleR00RRRLRRRLL boxR00RRRLRRRLL = true := by decide +kernel

theorem areaR00RRRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLRRRLL boxR00RRRLRRRLL).symm.trans geometryR00RRRLRRRLL) hit

def boxR00RRRLRRRLR : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-11029211364206961,-10763603109415486),(-17678029156913310,-16318180760227671),(-12916323731298583,-10995039131098383),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00RRRLRRRLRL : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-11029211364206961,-10763603109415486),(-17678029156913310,-16318180760227671),(-12916323731298583,-10995039131098383),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR00RRRLRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 1, 11, 7, 12, 0]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR00RRRLRRRLRL : EfficientHigh.check ruleR00RRRLRRRLRL boxR00RRRLRRRLRL = true := by decide +kernel

theorem areaR00RRRLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLRRRLRL boxR00RRRLRRRLRL).symm.trans geometryR00RRRLRRRLRL) hit

def boxR00RRRLRRRLRR : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-11029211364206961,-10763603109415486),(-17678029156913310,-16318180760227671),(-12916323731298583,-10995039131098383),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR00RRRLRRRLRRL : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-11029211364206961,-10763603109415486),(-17678029156913310,-16318180760227671),(-12916323731298583,-10995039131098383),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR00RRRLRRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RRRLRRRLRRL : EfficientHigh.check ruleR00RRRLRRRLRRL boxR00RRRLRRRLRRL = true := by decide +kernel

theorem areaR00RRRLRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLRRRLRRL boxR00RRRLRRRLRRL).symm.trans geometryR00RRRLRRRLRRL) hit

def boxR00RRRLRRRLRRR : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-11029211364206961,-10763603109415486),(-17678029156913310,-16318180760227671),(-12916323731298583,-10995039131098383),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR00RRRLRRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR00RRRLRRRLRRR : EfficientHigh.check ruleR00RRRLRRRLRRR boxR00RRRLRRRLRRR = true := by decide +kernel

theorem areaR00RRRLRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLRRRLRRR boxR00RRRLRRRLRRR).symm.trans geometryR00RRRLRRRLRRR) hit

theorem areaR00RRRLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRLRRRLRR 8 hit with left | right
  · exact areaR00RRRLRRRLRRL p w left
  · exact areaR00RRRLRRRLRRR p w right

theorem areaR00RRRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRLRRRLR 7 hit with left | right
  · exact areaR00RRRLRRRLRL p w left
  · exact areaR00RRRLRRRLRR p w right

theorem areaR00RRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRLRRRL 5 hit with left | right
  · exact areaR00RRRLRRRLL p w left
  · exact areaR00RRRLRRRLR p w right

def boxR00RRRLRRRR : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-11029211364206961,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10995039131098383),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00RRRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRLRRRR : EfficientHigh.check ruleR00RRRLRRRR boxR00RRRLRRRR = true := by decide +kernel

theorem areaR00RRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLRRRR boxR00RRRLRRRR).symm.trans geometryR00RRRLRRRR) hit

theorem areaR00RRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRLRRR 3 hit with left | right
  · exact areaR00RRRLRRRL p w left
  · exact areaR00RRRLRRRR p w right

theorem areaR00RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRLRR 2 hit with left | right
  · exact areaR00RRRLRRL p w left
  · exact areaR00RRRLRRR p w right

theorem areaR00RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRLR 4 hit with left | right
  · exact areaR00RRRLRL p w left
  · exact areaR00RRRLRR p w right

theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRL 4 hit with left | right
  · exact areaR00RRRLL p w left
  · exact areaR00RRRLR p w right

def boxR00RRRR : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11826036128581384,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10995039131098383),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 7, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,0) .done (.branch (0,0) (.branch (1,0) .done (.branch (0,1) .done .done)) .done)) .done)

theorem geometryR00RRRR : EfficientHigh.check ruleR00RRRR boxR00RRRR = true := by decide +kernel

theorem areaR00RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRR boxR00RRRR).symm.trans geometryR00RRRR) hit

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRR 1 hit with left | right
  · exact areaR00RRRL p w left
  · exact areaR00RRRR p w right

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 4 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 0 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (0,6853,18,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10969886707323504),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01L : Box := [(56593902016227524,57772941641565597),(28296951008113761,35371188760142201),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10969886707323504),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10969886707323504),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 7, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (0,6853,24,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02L : Box := [(56593902016227524,57772941641565597),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02RL : Box := [(57772941641565597,58362461454234633),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(58362461454234633,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02RRL : Box := [(58362461454234633,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit

def boxR02RRR : Box := [(58362461454234633,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit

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
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (0,6874,15,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,63668139768255964),(28296951008113761,30065510446120871),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-11875106629545272,-10763603109415486),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1174299551606019)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (0,6966,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-15069044353181680,-13992684042240132),(-16318180760227671,-13598483966856393),(-16342109646055785,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-15069044353181680,-13992684042240132),(-16318180760227671,-13598483966856393),(-16342109646055785,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨65715035547243008,[4, 9, 2, 1, 0]⟩,.terminal⟩,⟨⟨6342558490684928,[0, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-15069044353181680,-13992684042240132),(-16318180760227671,-13598483966856393),(-16342109646055785,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-15069044353181680,-14530864197710906),(-16318180760227671,-13598483966856393),(-16342109646055785,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨65715035547243008,[4, 9, 2, 1, 0]⟩,.terminal⟩,⟨⟨6342558490684928,[0, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-14530864197710906,-13992684042240132),(-16318180760227671,-13598483966856393),(-16342109646055785,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRL : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-14530864197710906,-13992684042240132),(-16318180760227671,-13598483966856393),(-16342109646055785,-12916323731298583),(-4079545190056918,-3399620991714099),(-4305441243766195,-2152720621883098)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨65715035547243008,[4, 9, 2, 1, 0]⟩,.terminal⟩,⟨⟨6342558490684928,[0, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit

def boxR04RRR : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-14530864197710906,-13992684042240132),(-16318180760227671,-13598483966856393),(-16342109646055785,-12916323731298583),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRRL : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-14530864197710906,-13992684042240132),(-16318180760227671,-13598483966856393),(-16342109646055785,-14629216688677184),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RRRLL : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-14530864197710906,-13992684042240132),(-16318180760227671,-13598483966856393),(-16342109646055785,-14629216688677184),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRRLL : FullHigh.Rule := .corner [⟨⟨65967116896358144,[4, 9, 2, 1, 0]⟩,.terminal⟩,⟨⟨6090477141569792,[0, 2, 1, 11, 12]⟩,.terminal⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR04RRRLL : EfficientHigh.check ruleR04RRRLL boxR04RRRLL = true := by decide +kernel

theorem areaR04RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLL boxR04RRRLL).symm.trans geometryR04RRRLL) hit

def boxR04RRRLR : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-14530864197710906,-13992684042240132),(-16318180760227671,-13598483966856393),(-16342109646055785,-14629216688677184),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRRLR : FullHigh.Rule := .corner [⟨⟨65715035547243008,[4, 9, 2, 1, 0]⟩,.terminal⟩,⟨⟨6342558490684928,[0, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR04RRRLR : EfficientHigh.check ruleR04RRRLR boxR04RRRLR = true := by decide +kernel

theorem areaR04RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLR boxR04RRRLR).symm.trans geometryR04RRRLR) hit

theorem areaR04RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRL 0 hit with left | right
  · exact areaR04RRRLL p w left
  · exact areaR04RRRLR p w right

def boxR04RRRR : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-14530864197710906,-13992684042240132),(-16318180760227671,-13598483966856393),(-14629216688677184,-12916323731298583),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 6, 1, 11, 7, 0]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRR : EfficientHigh.check ruleR04RRRR boxR04RRRR = true := by decide +kernel

theorem areaR04RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRR boxR04RRRR).symm.trans geometryR04RRRR) hit

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRR 6 hit with left | right
  · exact areaR04RRRL p w left
  · exact areaR04RRRR p w right

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 7 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (0,7471,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-15069044353181680,-13992684042240132),(-13598483966856393,-10878787173485114),(-14805668082365530,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 6, 1, 11, 7, 0]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (0,7471,7,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-14316039613181572,-13992684042240132),(-13598483966856393,-10878787173485114),(-15711999132687363,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (0,7471,8,0) = some boxR06 := by native_decide

def boxR07 : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-12886200774686968,-11839963420357035),(-20397725950284588,-19716397439505961),(-15118600522329384,-15069044353181680),(-5439393586742557,-4759469388399738),(-3229080932824647,-2152720621883098)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 2, 1]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (0,7561,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(7074237752028440,7958517471031995),(-21077650148627408,-20397725950284588),(-12382559265190453,-11839963420357035),(-20397725950284588,-19037877553598949),(-14635350591369663,-13992684042240132),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (0,7601,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(64847179393594037,66026219018932111),(31834069884127981,35371188760142201),(7074237752028440,7958517471031995),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-21757574346970227,-19037877553598949),(-13248961761503989,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 9, 5, 10, 1, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (0,7635,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(64847179393594037,66026219018932111),(28296951008113761,31834069884127981),(7074237752028440,7958517471031995),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-21757574346970227,-19037877553598949),(-13664081237300850,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 2, 6, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (0,7635,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(64847179393594037,66026219018932111),(31834069884127981,35371188760142201),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-14896116936129759,-12916323731298583),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def boxR11L : Box := [(64847179393594037,65436699206263074),(31834069884127981,35371188760142201),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-14896116936129759,-12916323731298583),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨40796181156241920,[9, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31261412881686016,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(65436699206263074,66026219018932111),(31834069884127981,35371188760142201),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-14896116936129759,-12916323731298583),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def boxR11RL : Box := [(65436699206263074,66026219018932111),(31834069884127981,35371188760142201),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-10763603109415486,-10225422953944712),(-21757574346970227,-19037877553598949),(-14896116936129759,-12916323731298583),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def boxR11RLL : Box := [(65436699206263074,66026219018932111),(31834069884127981,35371188760142201),(7074237752028440,10611356628042660),(-20397725950284588,-19717801751941769),(-10763603109415486,-10225422953944712),(-21757574346970227,-19037877553598949),(-14896116936129759,-12916323731298583),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨40796181156241920,[9, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31261412881686016,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit

def boxR11RLR : Box := [(65436699206263074,66026219018932111),(31834069884127981,35371188760142201),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-10763603109415486,-10225422953944712),(-21757574346970227,-19037877553598949),(-14896116936129759,-12916323731298583),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(65436699206263074,66026219018932111),(31834069884127981,35371188760142201),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-10225422953944712,-9687242798473938),(-21757574346970227,-19037877553598949),(-14896116936129759,-12916323731298583),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨40796181156241920,[9, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31261412881686016,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit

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

theorem source_R11 : stationaryView.lookup (0,7657,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-14175049562959141,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (0,7657,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-14268380720484886,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (0,7657,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(10611356628042660,12379916066049770),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-14163394967699446,-12916323731298583),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (0,7838,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-13482643097817109,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨6950958654500864,[0, 9, 5, 1, 11, 4]⟩,.terminal⟩,⟨⟨65106635383427072,[2, 1, 11, 4, 0, 9]⟩,.terminal⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (0,7838,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0000B004
