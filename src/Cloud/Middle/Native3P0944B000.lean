import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0944B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def boxR00L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def boxR00LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 9, 1, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def boxR00LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

theorem exactR00LRL : native3View.lookup (944,126,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(944,126,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

theorem exactR00LRR : native3View.lookup (944,126,1,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(944,126,1,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def boxR00RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 10]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def boxR00RRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 9, 1, 5, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

theorem exactR00RRR : native3View.lookup (944,126,2,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(944,126,2,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (944,126,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def boxR01L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 9, 1, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 9 true) .terminal .terminal))⟩] (.branch (2,0) .done .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def boxR01RL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def boxR01RLL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 9, 1, 10]⟩,.terminal⟩] (.branch (1,1) .done (.branch (1,0) (.branch (2,3) .done (.branch (2,1) (.branch (0,1) .done (.branch (2,0) .done .done)) .done)) .done))

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

theorem exactR01RLR : native3View.lookup (944,126,3,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(944,126,3,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 9, 1, 8, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (944,126,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def boxR02L : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 4, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (944,135,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(224607048626902978,226375608064910089),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def boxR03L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def boxR03LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 7, 12, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def boxR03RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def boxR03RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 7, 12, 1, 3, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 7, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 6 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (944,141,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR04L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR04LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR04LRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(224607048626902978,226375608064910089),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(224607048626902978,226375608064910089),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

theorem exactR04LRR : native3View.lookup (944,257,0,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(944,257,0,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 1 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-679924198342820,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR04RL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-679924198342820,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 4, 10]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-679924198342820,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 5, 10]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (944,257,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(68384298269608258,70742377520284405),(339563412097365133,353711887601422013),(224607048626902978,226375608064910089),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR05L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR05RL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR05RLL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 4, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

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

theorem source_R05 : hybridView.lookup (944,286,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 10]⟩,.terminal⟩] (.branch (1,1) .done (.branch (1,0) (.branch (0,1) (.branch (2,3) .done (.branch (2,1) (.branch (0,3) .done .done) .done)) .done) .done))

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨69894419779558656,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨2163174258369280,[0, 2, 12, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (944,378,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR07LL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 3, 10]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR07LRL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 3, 10]⟩,.terminal⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR07LRR : native3View.lookup (944,378,0,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(944,378,0,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 1 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨69894419779558656,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨2163174258369280,[0, 2, 12, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (944,378,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR08LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR08LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR08LLL : native3View.lookup (944,378,1,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(944,378,1,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR08LLR : native3View.lookup (944,378,2,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(944,378,2,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 5, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨69894419779558656,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨2163174258369280,[0, 2, 12, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (944,378,2,0) = some boxR08 := by native_decide
end FifthStrict.CloudMiddle.Native3P0944B000
