import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0864B006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def boxR00L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def boxR00LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def boxR00LLL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨31727848088936192,[9, 2, 10, 1, 12, 0]⟩,.terminal⟩,⟨⟨1109839940353280,[0, 9, 2, 1, 8]⟩,.terminal⟩,⟨⟨4107056702116096,[0, 9, 2, 7, 1]⟩,.terminal⟩,⟨⟨34343531367532800,[0, 9, 2, 1]⟩,.terminal⟩,⟨⟨769317938989568,[9, 2, 10, 1, 5, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def boxR00RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def boxR00RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨31727848088936192,[9, 2, 10, 1, 12, 0]⟩,.terminal⟩,⟨⟨1109839940353280,[0, 9, 2, 1, 8]⟩,.terminal⟩,⟨⟨4107056702116096,[0, 9, 2, 7, 1]⟩,.terminal⟩,⟨⟨34343531367532800,[0, 9, 2, 1]⟩,.terminal⟩,⟨⟨769317938989568,[9, 2, 10, 1, 5, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (864,917,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def boxR01L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def boxR01LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def boxR01LLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨32724574095198976,[9, 2, 10, 1, 12, 0]⟩,.terminal⟩,⟨⟨33548374619193600,[0, 9, 2, 1]⟩,.terminal⟩,⟨⟨1044192077382912,[0, 9, 2, 1, 8]⟩,.terminal⟩,⟨⟨745843523356672,[0, 9, 2, 1, 5]⟩,.terminal⟩,⟨⟨3994609722795776,[9, 2, 7, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def boxR01RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨32724574095198976,[9, 2, 10, 1, 12, 0]⟩,.terminal⟩,⟨⟨33548374619193600,[0, 9, 2, 1]⟩,.terminal⟩,⟨⟨1044192077382912,[0, 9, 2, 1, 8]⟩,.terminal⟩,⟨⟨745843523356672,[0, 9, 2, 1, 5]⟩,.terminal⟩,⟨⟨3994609722795776,[9, 2, 7, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (864,927,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def boxR02L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def boxR02LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def boxR02LLL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def boxR02RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def boxR02RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def boxR02RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

theorem exactR02RRL : native3View.lookup (864,930,0,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(864,930,0,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (864,930,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def boxR03L : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def boxR03LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def boxR03RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (864,932,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(0,1359848396685639),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(0,1359848396685639),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(0,1359848396685639),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨57702434922501120,[9, 2, 10, 1, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2548151490247936,[2, 1, 8, 5, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2025221432522752,[2, 1, 8, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9781786192656128,[9, 2, 7, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (864,1000,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195)]

def boxR05L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195)]

def boxR05LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 3, 5, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195)]

def boxR05RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 8, 4, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 4, 0]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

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

theorem source_R05 : hybridView.lookup (864,1024,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR06LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR06LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR06LRL : native3View.lookup (864,1046,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(864,1046,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR06LRR : native3View.lookup (864,1046,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(864,1046,1,0),boxR06LRR,exactR06LRR,hit⟩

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

def boxR06R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (864,1046,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR07LL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR07LRL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR07LRL : native3View.lookup (864,1046,2,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(864,1046,2,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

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

def boxR07R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (864,1046,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (864,1046,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195)]

def boxR09LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195)]

def boxR09LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5, 0]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5, 0]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 4, 0]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (864,1083,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def boxR10L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def boxR10RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def boxR10RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

theorem exactR10RRR : native3View.lookup (864,1091,0,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(864,1091,0,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (864,1091,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def boxR11L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (864,1119,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def boxR12L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def boxR12LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def boxR12LLL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def boxR12RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (1,3) (.branch (0,1) (.branch (2,3) (.branch (2,1) .done (.branch (0,3) .done .done)) .done) .done) .done))

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (864,1119,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(68384298269608258,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

def boxR13L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

def boxR13LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

def boxR13LLL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

def boxR13RL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

def boxR13RLL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

theorem exactR13RLL : native3View.lookup (864,1142,0,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(864,1142,0,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) (.branch (1,0) (.branch (0,1) .done (.branch (2,0) .done (.branch (0,0) .done .done))) .done) .done) .done)

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (864,1142,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(68384298269608258,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-5381801554707744,-4305441243766195)]

def boxR14L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-5381801554707744,-4305441243766195)]

def boxR14LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-5381801554707744,-4305441243766195)]

def boxR14LLL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-5381801554707744,-4305441243766195)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-5381801554707744,-4305441243766195)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-5381801554707744,-4305441243766195)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-5381801554707744,-4305441243766195)]

def boxR14RL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-5381801554707744,-4305441243766195)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-5381801554707744,-4305441243766195)]

def boxR14RRL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-5381801554707744,-4305441243766195)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-5381801554707744,-4305441243766195)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 6 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (864,1147,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,68384298269608258),(339563412097365133,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

def boxR15L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

def boxR15LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

def boxR15LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

theorem exactR15LLR : native3View.lookup (864,1180,0,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(864,1180,0,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

def boxR15LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

theorem exactR15LRR : native3View.lookup (864,1180,1,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(864,1180,1,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 6 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (864,1180,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0864B006
