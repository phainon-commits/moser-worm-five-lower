import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0880B175
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def boxR00L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def boxR00RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def boxR00RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

theorem exactR00RLL : native3View.lookup (880,18712,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,18712,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 3, 8, 5]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def boxR00RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

theorem exactR00RRL : native3View.lookup (880,18712,1,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,18712,1,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 8, 5]⟩,.terminal⟩] .done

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

theorem source_R00 : hybridView.lookup (880,18712,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def boxR01L : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def boxR01LL : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def boxR01LLL : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 3, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def boxR01LRL : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 3, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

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

def boxR01R : Box := [(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 3, 8]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (880,18712,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195)]

def boxR02LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 3, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done (.branch (2,0) (.branch (2,1) .done (.branch (1,3) (.branch (0,3) .done .done) .done)) .done)) .done))

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195)]

def boxR02LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨1929910111765760,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨59792994318477824,[10, 11, 3, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4700008458921472,[6, 2, 10, 11, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5634681148762880,[0, 2, 7, 11, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195)]

theorem exactR02LRR : native3View.lookup (880,18858,0,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,18858,0,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 6 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨1929910111765760,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨59792994318477824,[10, 11, 3, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4700008458921472,[6, 2, 10, 11, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5634681148762880,[0, 2, 7, 11, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done .done))

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (880,18858,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def boxR03L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def boxR03LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def boxR03LLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 11, 3, 5]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def boxR03LRL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

theorem exactR03LRL : native3View.lookup (880,18868,0,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,18868,0,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def boxR03RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 11, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def boxR03RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 3, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 3, 8, 5]⟩,(.rotate 6 .terminal)⟩] .done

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

theorem source_R03 : hybridView.lookup (880,18868,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def boxR04L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 5]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def boxR04RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def boxR04RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 11, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 3, 8, 5]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,3537118876014220),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 11, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) (.branch (2,1) .done (.branch (0,1) .done (.branch (1,0) .done .done))) .done) .done)

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (880,18868,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 4]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]

def boxR05RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]

def boxR05RLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]

theorem exactR05RLL : native3View.lookup (880,18888,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,18888,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 4]⟩,.terminal⟩] (.branch (1,0) (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (0,0) .done (.branch (2,3) .done (.branch (2,0) .done .done)))) .done)) .done)

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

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

theorem source_R05 : hybridView.lookup (880,18888,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 4]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 8, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (880,18888,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def boxR07LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def boxR07LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 4]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

theorem exactR07LLR : native3View.lookup (880,18891,0,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,18891,0,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 1, 3, 4]⟩,(.rotate 8 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def boxR07RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def boxR07RLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 4]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

theorem exactR07RLR : native3View.lookup (880,18891,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,18891,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 1, 3, 4]⟩,(.rotate 8 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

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

theorem source_R07 : hybridView.lookup (880,18891,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]

def boxR08L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]

def boxR08LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]

def boxR08LLL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 4]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 5]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]

def boxR08RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]

def boxR08RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (880,18897,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def boxR09L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def boxR09LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 3, 5]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 3, 4]⟩,(.rotate 6 .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done (.branch (0,1) (.branch (1,0) (.branch (2,3) .done .done) .done) .done)))

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (880,18922,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def boxR10L : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def boxR10LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 3, 4]⟩,(.rotate 6 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (880,18922,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195)]

def boxR11L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 11, 3, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (880,18940,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195)]

def boxR12L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 3, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195)]

def boxR12RL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 3, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 3, 5]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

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

theorem source_R12 : hybridView.lookup (880,18940,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195)]

def boxR13L : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 11, 3, 8, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (880,18940,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195)]

def boxR14L : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (880,18940,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def boxR15L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def boxR15LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def boxR15LLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 11, 3, 5]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def boxR15LRL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 3, 5]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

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

def boxR15R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def boxR15RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def boxR15RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def boxR15RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (880,18952,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0880B175
