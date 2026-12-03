import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0880B019
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(20397725950284586,21757574346970226),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR00L : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(20397725950284586,21757574346970226),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR00LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(20397725950284586,21757574346970226),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 1]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(20397725950284586,21757574346970226),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(20397725950284586,21757574346970226),(-11839963420357035,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR00RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(20397725950284586,21757574346970226),(-11839963420357035,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(20397725950284586,21757574346970226),(-11839963420357035,-10763603109415486),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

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

theorem source_R00 : hybridView.lookup (880,6722,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR01L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨40435575689361664,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17721525731916288,[8, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1326933508496384,[8, 0, 9, 6, 2, 7, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12573559108153600,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 8, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (880,6751,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR02L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR02LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(19037877553598947,20397725950284586),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR02LLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(19037877553598947,20397725950284586),(-10763603109415486,-9687242798473938),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195)]

theorem exactR02LLL : native3View.lookup (880,6753,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6753,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(19037877553598947,20397725950284586),(-10763603109415486,-9687242798473938),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195)]

theorem exactR02LLR : native3View.lookup (880,6753,1,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6753,1,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(20397725950284586,21757574346970226),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨30381783408416512,[6, 2, 7, 3, 8, 4, 5, 0]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 2 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨8385425229878272,[6, 2, 7, 3, 8, 0]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨33290385399633152,[6, 2, 7, 3, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨30381783408416512,[6, 2, 7, 3, 8, 4, 5, 0]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 2 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨8385425229878272,[6, 2, 7, 3, 8, 0]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨33290385399633152,[6, 2, 7, 3, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (880,6753,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR03L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (1,1) .done .done) .done)

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨30381783408416512,[6, 2, 7, 3, 8, 4, 5, 0]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 2 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨8385425229878272,[6, 2, 7, 3, 8, 0]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨33290385399633152,[6, 2, 7, 3, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (880,6753,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR04L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR04LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(19037877553598947,20397725950284586),(-10763603109415486,-9687242798473938),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR04LLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(19037877553598947,20397725950284586),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195)]

theorem exactR04LLL : native3View.lookup (880,6753,2,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6753,2,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(19037877553598947,20397725950284586),(-10763603109415486,-9687242798473938),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195)]

theorem exactR04LLR : native3View.lookup (880,6753,3,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6753,3,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(20397725950284586,21757574346970226),(-10763603109415486,-9687242798473938),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨30381783408416512,[6, 2, 7, 3, 8, 4, 5, 0]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 2 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨8385425229878272,[6, 2, 7, 3, 8, 0]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨33290385399633152,[6, 2, 7, 3, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨30381783408416512,[6, 2, 7, 3, 8, 4, 5, 0]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 2 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨8385425229878272,[6, 2, 7, 3, 8, 0]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨33290385399633152,[6, 2, 7, 3, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (880,6753,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(61310060517579817,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (880,6894,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(61310060517579817,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR06RL : Box := [(61310060517579817,63668139768255964),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR06RLL : Box := [(61310060517579817,63668139768255964),(342216251254375798,343100530973379353),(3537118876014220,5305678314021330),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(61310060517579817,63668139768255964),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(63668139768255964,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR06RRL : Box := [(63668139768255964,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,5305678314021330),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(63668139768255964,66026219018932111),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR06RRR : native3View.lookup (880,6894,0,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6894,0,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 0 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (880,6894,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (880,6894,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done (.branch (0,3) .done .done))

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(61310060517579817,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (880,6894,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(61310060517579817,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR09RL : Box := [(61310060517579817,63668139768255964),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR09RLL : Box := [(61310060517579817,63668139768255964),(342216251254375798,343100530973379353),(3537118876014220,5305678314021330),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR09RLL : native3View.lookup (880,6894,1,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6894,1,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(61310060517579817,63668139768255964),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(63668139768255964,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR09RRL : Box := [(63668139768255964,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,5305678314021330),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(63668139768255964,66026219018932111),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR09RRR : native3View.lookup (880,6894,2,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6894,2,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 2 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 0 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (880,6894,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR10L : Box := [(61310060517579817,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR10LL : Box := [(61310060517579817,63668139768255964),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(63668139768255964,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨70279367856808192,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨1778226181119744,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 0 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR10RL : Box := [(61310060517579817,63668139768255964),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR10RLL : Box := [(61310060517579817,63668139768255964),(342216251254375798,343100530973379353),(3537118876014220,5305678314021330),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR10RLL : native3View.lookup (880,6894,3,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6894,3,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(61310060517579817,63668139768255964),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR10RLR : native3View.lookup (880,6894,4,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6894,4,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(63668139768255964,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 0 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (880,6894,6,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR11L : Box := [(61310060517579817,63668139768255964),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(63668139768255964,66026219018932111),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (880,6897,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,75458536021636699),(341331971535372243,343100530973379353),(0,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR12LL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR12LRL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR12LRR : native3View.lookup (880,6906,0,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6906,0,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(0,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR12RL : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(0,3537118876014220),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR12RLL : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(0,3537118876014220),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR12RLL : native3View.lookup (880,6906,1,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6906,1,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(0,3537118876014220),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR12RLR : native3View.lookup (880,6906,2,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6906,2,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR12RRL : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR12RRL : native3View.lookup (880,6906,3,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6906,3,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR12RRR : native3View.lookup (880,6906,4,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6906,4,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (880,6906,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,75458536021636699),(341331971535372243,343100530973379353),(0,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR13LL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR13LLL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR13LLR : native3View.lookup (880,6906,5,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6906,5,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR13LRL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR13LRL : native3View.lookup (880,6906,6,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6906,6,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR13LRR : native3View.lookup (880,6906,7,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6906,7,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 5 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(0,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR13RL : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(0,3537118876014220),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,0) .done (.branch (2,0) (.branch (2,3) .done (.branch (1,1) (.branch (0,1) .done .done) .done)) .done))

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR13RRL : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR13RRR : native3View.lookup (880,6906,8,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6906,8,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (880,6906,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,75458536021636699),(341331971535372243,343100530973379353),(0,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR14LL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR14LRL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR14LRL : native3View.lookup (880,6906,9,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6906,9,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR14LRR : native3View.lookup (880,6906,10,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6906,10,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 5 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(0,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR14RL : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(0,3537118876014220),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR14RLL : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(0,3537118876014220),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR14RLL : native3View.lookup (880,6906,11,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6906,11,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(0,3537118876014220),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR14RLR : native3View.lookup (880,6906,12,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6906,12,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR14RRL : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR14RRL : native3View.lookup (880,6906,13,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6906,13,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR14RRR : native3View.lookup (880,6906,14,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6906,14,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 5 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (880,6906,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,75458536021636699),(341331971535372243,343100530973379353),(0,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR15LL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (2,1) .done (.branch (2,3) .done (.branch (1,3) .done (.branch (1,1) .done .done)))))

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(0,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR15RL : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(0,3537118876014220),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR15RLL : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(0,3537118876014220),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR15RLL : native3View.lookup (880,6906,15,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6906,15,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(0,3537118876014220),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR15RRL : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR15RRL : native3View.lookup (880,6906,16,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6906,16,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR15RRR : native3View.lookup (880,6906,17,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,6906,17,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 5 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (880,6906,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0880B019
