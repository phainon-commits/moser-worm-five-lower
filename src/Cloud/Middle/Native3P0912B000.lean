import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0912B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-6458161865649292,-4305441243766195)]

def boxR00L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-6458161865649292,-4305441243766195)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 9, 1, 10]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-4305441243766195)]

def boxR00RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-4305441243766195)]

def boxR00RLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-4305441243766195)]

theorem exactR00RLL : native3View.lookup (912,220,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(912,220,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-4305441243766195)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 9, 1, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-4305441243766195)]

def boxR00RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-4305441243766195)]

theorem exactR00RRL : native3View.lookup (912,220,1,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(912,220,1,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-4305441243766195)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 9, 1, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (912,220,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def boxR01L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def boxR01LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨69894419779558656,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨2163174258369280,[12, 1, 3, 4, 0, 2]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 10]⟩,(.rotate 3 .terminal)⟩] (.branch (1,0) .done (.branch (1,1) .done (.branch (2,3) .done (.branch (0,3) .done .done))))

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def boxR01RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨69894419779558656,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨2163174258369280,[12, 1, 3, 4, 0, 2]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 10]⟩,(.rotate 3 .terminal)⟩] (.branch (1,0) .done (.branch (1,1) .done .done))

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (912,412,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def boxR02LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨69894419779558656,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨2163174258369280,[12, 1, 3, 4, 0, 2]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def boxR02LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

theorem exactR02LRL : native3View.lookup (912,412,0,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(912,412,0,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

theorem exactR02LRR : native3View.lookup (912,412,1,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(912,412,1,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def boxR02RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨69894419779558656,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨2163174258369280,[12, 1, 3, 4, 0, 2]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def boxR02RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

theorem exactR02RRL : native3View.lookup (912,412,2,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(912,412,2,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

theorem exactR02RRR : native3View.lookup (912,412,3,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(912,412,3,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (912,412,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

def boxR03LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨69894419779558656,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨2163174258369280,[12, 1, 3, 4, 0, 2]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

def boxR03LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

theorem exactR03LRL : native3View.lookup (912,412,4,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(912,412,4,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

theorem exactR03LRR : native3View.lookup (912,412,5,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(912,412,5,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 3 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

def boxR03RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨69894419779558656,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨2163174258369280,[12, 1, 3, 4, 0, 2]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

def boxR03RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 10]⟩,(.rotate 3 .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

theorem exactR03RRR : native3View.lookup (912,412,6,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(912,412,6,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 5 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (912,412,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

def boxR04LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨69894419779558656,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨2163174258369280,[12, 1, 3, 4, 0, 2]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

def boxR04LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

theorem exactR04LRL : native3View.lookup (912,412,7,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(912,412,7,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

theorem exactR04LRR : native3View.lookup (912,412,8,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(912,412,8,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

def boxR04RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨69894419779558656,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨2163174258369280,[12, 1, 3, 4, 0, 2]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

def boxR04RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

theorem exactR04RRL : native3View.lookup (912,412,9,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(912,412,9,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

theorem exactR04RRR : native3View.lookup (912,412,10,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(912,412,10,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 5 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (912,412,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR05L : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR05LL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR05LLL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨41313130533795840,[12, 1, 3, 10, 0, 2]⟩,.terminal⟩,⟨⟨30276632057722880,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨467831446409216,[0, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 4 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR05LRL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨41313130533795840,[12, 1, 3, 10, 0, 2]⟩,.terminal⟩,⟨⟨30276632057722880,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨467831446409216,[0, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 4 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR05RL : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 10]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR05RRL : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 10]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨41313130533795840,[12, 1, 3, 10, 0, 2]⟩,.terminal⟩,⟨⟨30276632057722880,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨467831446409216,[0, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 4 hit with left | right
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

theorem source_R05 : hybridView.lookup (912,418,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR06L : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR06LL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR06LLL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨41313130533795840,[12, 1, 3, 10, 0, 2]⟩,.terminal⟩,⟨⟨30276632057722880,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨467831446409216,[0, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 4 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR06LRL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 5, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨41313130533795840,[12, 1, 3, 10, 0, 2]⟩,.terminal⟩,⟨⟨30276632057722880,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨467831446409216,[0, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 4 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR06RL : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR06RLL : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 10]⟩,.terminal⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨41313130533795840,[12, 1, 3, 10, 0, 2]⟩,.terminal⟩,⟨⟨30276632057722880,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨467831446409216,[0, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 4 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 10]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (912,418,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-6799241983428197,-6119317785085377),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR07L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-6799241983428197,-6119317785085377),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR07LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-6799241983428197,-6119317785085377),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-6799241983428197,-6119317785085377),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨1107621163768320,[0, 2, 12, 1, 10]⟩,.terminal⟩,⟨⟨36688677461030656,[12, 1, 3, 10, 0, 2]⟩,.terminal⟩,⟨⟨34261295413128960,[0, 2, 12, 1, 4]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 4 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-6799241983428197,-6119317785085377),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR07RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-6799241983428197,-6119317785085377),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-6799241983428197,-6119317785085377),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨1107621163768320,[0, 2, 12, 1, 10]⟩,.terminal⟩,⟨⟨36688677461030656,[12, 1, 3, 10, 0, 2]⟩,.terminal⟩,⟨⟨34261295413128960,[0, 2, 12, 1, 4]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 4 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (912,421,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-6799241983428197,-6119317785085377),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR08L : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-6799241983428197,-6119317785085377),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 10]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-6799241983428197,-6119317785085377),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR08RL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-6799241983428197,-6119317785085377),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 10]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-6799241983428197,-6119317785085377),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨1107621163768320,[0, 2, 12, 1, 10]⟩,.terminal⟩,⟨⟨36688677461030656,[12, 1, 3, 10, 0, 2]⟩,.terminal⟩,⟨⟨34261295413128960,[0, 2, 12, 1, 4]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 4 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (912,421,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-6799241983428197,-6119317785085377),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR09L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-6799241983428197,-6119317785085377),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR09LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-6799241983428197,-6119317785085377),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-6799241983428197,-6119317785085377),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨1107621163768320,[0, 2, 12, 1, 10]⟩,.terminal⟩,⟨⟨36688677461030656,[12, 1, 3, 10, 0, 2]⟩,.terminal⟩,⟨⟨34261295413128960,[0, 2, 12, 1, 4]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 4 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-6799241983428197,-6119317785085377),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 5, 10]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (912,421,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-6119317785085377,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR10L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-6119317785085377,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 4, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-6119317785085377,-5439393586742557),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR10RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-6119317785085377,-5439393586742557),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR10RLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(224607048626902978,226375608064910089),(-6119317785085377,-5439393586742557),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (2,3) .done (.branch (2,1) .done .done))) .done))

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(224607048626902978,226375608064910089),(-6119317785085377,-5439393586742557),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 1 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-6119317785085377,-5439393586742557),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (912,423,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-6119317785085377,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR11L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-6119317785085377,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR11LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-6119317785085377,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-6119317785085377,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 5, 4, 10]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-6119317785085377,-5439393586742557),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 5, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (912,423,1,0) = some boxR11 := by native_decide
end FifthStrict.CloudMiddle.Native3P0912B000
