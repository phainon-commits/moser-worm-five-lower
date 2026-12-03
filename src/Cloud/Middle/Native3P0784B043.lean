import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0784B043
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 3, 12, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (784,7419,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 3, 12, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (784,7419,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR02LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR02LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR02LLL : native3View.lookup (784,7419,2,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,7419,2,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR02LLR : native3View.lookup (784,7419,3,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,7419,3,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 3, 12, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (784,7419,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 3, 12, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (784,7419,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 3, 12, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (784,7419,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done (.branch (1,0) .done (.branch (2,1) (.branch (2,0) (.branch (0,1) .done (.branch (1,3) .done .done)) .done) .done))))

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR05RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR05RLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 12, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR05RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 6 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (784,7421,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR06LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR06LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 12, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) (.branch (2,3) .done .done) .done) .done))

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR06LRR : native3View.lookup (784,7426,0,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,7426,0,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨5386230387797504,[2, 10, 11, 12, 4, 0]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24716950713208064,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨41954412936922368,[2, 10, 1, 3, 12, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (2,1) .done .done)) .done))

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (784,7426,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 3, 12, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨5386230387797504,[2, 10, 11, 12, 4, 0]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24716950713208064,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨41954412936922368,[2, 10, 1, 3, 12, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (2,1) .done .done)) .done))

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (784,7426,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR08LL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 11, 3, 12, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 3 6 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨5386230387797504,[2, 10, 11, 12, 4, 0]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24716950713208064,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨41954412936922368,[2, 10, 1, 3, 12, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (2,1) .done .done)) .done))

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (784,7426,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 3, 12, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨5386230387797504,[2, 10, 11, 12, 4, 0]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24716950713208064,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨41954412936922368,[2, 10, 1, 3, 12, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (2,1) .done .done)) .done))

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (784,7426,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR10L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR10LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR10LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR10LLL : native3View.lookup (784,7426,1,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,7426,1,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR10LLR : native3View.lookup (784,7426,2,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,7426,2,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 1 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨5386230387797504,[2, 10, 11, 12, 4, 0]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24716950713208064,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨41954412936922368,[2, 10, 1, 3, 12, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (2,1) .done .done)) .done))

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (784,7426,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR11L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR11LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR11LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 1 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨5386230387797504,[2, 10, 11, 12, 4, 0]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24716950713208064,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨41954412936922368,[2, 10, 1, 3, 12, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (2,1) .done .done)) .done))

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (784,7426,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR12LL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR12LLL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR12LLL : native3View.lookup (784,7426,3,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,7426,3,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 12, 4]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (1,3) .done .done))) .done)

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 1 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨5386230387797504,[2, 10, 11, 12, 4, 0]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24716950713208064,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨41954412936922368,[2, 10, 1, 3, 12, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (2,1) .done .done)) .done))

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (784,7426,6,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR13LL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨5386230387797504,[2, 10, 11, 12, 4, 0]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24716950713208064,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨41954412936922368,[2, 10, 1, 3, 12, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (2,1) .done .done)) .done))

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (784,7426,7,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨55365837318055936,[7, 10, 1, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 3 6 true (.side 6 true) .terminal .terminal))⟩,⟨⟨16691756719872000,[7, 10, 1, 3, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 10 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (784,7543,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR15LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-2152720621883098,0)]

def boxR15LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR15LLL : native3View.lookup (784,7582,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,7582,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-1076360310941549,0)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨14935471656101376,[7, 10, 1, 8, 5, 4, 0, 9, 6, 2]⟩,(.cut 2 7 true (.side 8 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨10503885488331264,[7, 10, 1, 11, 8, 5, 4, 0, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨8702284552296704,[12, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8870829332779520,[2, 7, 10, 1, 8, 3, 5, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16143194357497600,[7, 10, 1, 11, 8, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12901928650921472,[7, 10, 1, 8, 3, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨14935471656101376,[7, 10, 1, 8, 5, 4, 0, 9, 6, 2]⟩,(.cut 2 7 true (.side 8 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨10503885488331264,[7, 10, 1, 11, 8, 5, 4, 0, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨8702284552296704,[12, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8870829332779520,[2, 7, 10, 1, 8, 3, 5, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16143194357497600,[7, 10, 1, 11, 8, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12901928650921472,[7, 10, 1, 8, 3, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,0) (.branch (2,3) .done (.branch (0,3) .done (.branch (1,3) (.branch (0,0) .done .done) .done))) .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (784,7582,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0784B043
