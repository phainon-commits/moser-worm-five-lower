import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0770B020
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR00L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR00LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR00LLL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR00LRL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR00RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR00RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR00RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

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

theorem source_R00 : hybridView.lookup (770,4801,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def boxR01L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def boxR01LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def boxR01LLL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(0,1076360310941548)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def boxR01LRL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(0,1076360310941548)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 6 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def boxR01RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def boxR01RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(0,1076360310941548)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def boxR01RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(0,1076360310941548)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 6 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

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

theorem source_R01 : hybridView.lookup (770,4813,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR02L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR02LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR02LRL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(1768559438007110,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(1768559438007110,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

theorem exactR02LRR : native3View.lookup (770,4818,0,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4818,0,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 1 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR02RL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (770,4818,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR03L : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR03LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR03RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 12]⟩,.terminal⟩] .done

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

theorem source_R03 : hybridView.lookup (770,4818,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR04RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR04RLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR04RLR : native3View.lookup (770,4823,0,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4823,0,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (770,4823,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR05LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR05LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR05LLL : native3View.lookup (770,4823,1,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4823,1,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR05LLR : native3View.lookup (770,4823,2,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4823,2,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR05LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR05LRL : native3View.lookup (770,4823,3,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4823,3,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR05LRR : native3View.lookup (770,4823,4,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4823,4,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR05RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR05RLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR05RLL : native3View.lookup (770,4823,5,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4823,5,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR05RLR : native3View.lookup (770,4823,6,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4823,6,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR05RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR05RRL : native3View.lookup (770,4823,7,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4823,7,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR05RRR : native3View.lookup (770,4823,8,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4823,8,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 5 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (770,4823,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (770,4823,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def boxR07L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def boxR07LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def boxR07LLL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(0,1076360310941548)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def boxR07LRL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(0,1076360310941548)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 6 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def boxR07RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def boxR07RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(0,1076360310941548)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def boxR07RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(0,1076360310941548)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 6 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (770,4827,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(0,1076360310941548)]

def boxR08L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(0,1076360310941548)]

def boxR08LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(0,1076360310941548)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(0,1076360310941548)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,3) .done (.branch (1,1) .done (.branch (2,1) (.branch (0,3) .done .done) .done)))

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(0,1076360310941548)]

def boxR08RL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(0,1076360310941548)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(0,1076360310941548)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (770,4831,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(0,1076360310941548)]

def boxR09L : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(0,1076360310941548)]

def boxR09LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(0,1076360310941548)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(0,1076360310941548)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(0,1076360310941548)]

def boxR09RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(0,1076360310941548)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(0,1076360310941548)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (770,4831,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,71921417145622478),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-679924198342820,0),(0,538180155470774)]

def boxR10L : Box := [(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-679924198342820,0),(0,538180155470774)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-679924198342820,0),(0,538180155470774)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (770,4833,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR11L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (770,4843,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def boxR12LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def boxR12LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR12LLL : native3View.lookup (770,4843,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4843,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR12LLR : native3View.lookup (770,4843,1,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4843,1,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 5 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def boxR12LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR12LRL : native3View.lookup (770,4843,2,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4843,2,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR12LRR : native3View.lookup (770,4843,3,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4843,3,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR12RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR12RLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR12RLL : native3View.lookup (770,4843,4,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4843,4,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR12RLR : native3View.lookup (770,4843,5,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4843,5,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR12RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR12RRL : native3View.lookup (770,4843,6,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4843,6,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR12RRR : native3View.lookup (770,4843,7,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4843,7,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (770,4843,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR13RL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR13RLL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR13RLL : native3View.lookup (770,4843,8,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4843,8,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR13RRL : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR13RRL : native3View.lookup (770,4843,9,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4843,9,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR13RRR : native3View.lookup (770,4843,10,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4843,10,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 1 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (770,4843,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 4, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR14RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR14RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR14RLR : native3View.lookup (770,4846,0,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4846,0,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (770,4846,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,0) .done (.branch (1,3) .done (.branch (0,3) (.branch (2,3) .done .done) .done))) .done))

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR15RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR15RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR15RLL : native3View.lookup (770,4854,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4854,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR15RLR : native3View.lookup (770,4854,1,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4854,1,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR15RRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR15RRL : native3View.lookup (770,4854,2,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4854,2,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR15RRR : native3View.lookup (770,4854,3,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,4854,3,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 5 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (770,4854,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0770B020
