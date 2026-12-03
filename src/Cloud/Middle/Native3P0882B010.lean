import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0882B010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR00L : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR00LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] (.branch (2,1) .done .done)

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR00LRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]

theorem exactR00LRL : native3View.lookup (882,2506,1,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2506,1,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]

theorem exactR00LRR : native3View.lookup (882,2506,2,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2506,2,0),boxR00LRR,exactR00LRR,hit⟩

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

def boxR00R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (882,2506,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR01L : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR01LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 4, 12]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,0) (.branch (1,0) .done (.branch (2,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done))) .done))

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 8, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR01RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR01RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

theorem exactR01RRR : native3View.lookup (882,2562,0,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2562,0,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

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

theorem source_R01 : hybridView.lookup (882,2562,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR02L : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR02LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR02LRL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR02RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR02RRL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

theorem exactR02RRR : native3View.lookup (882,2587,0,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2587,0,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (882,2587,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR03L : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR03LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR03RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR03RRL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-5381801554707744,-4305441243766195),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

theorem exactR03RRR : native3View.lookup (882,2587,1,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2587,1,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 5 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (882,2587,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR04LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-4305441243766195,-3229080932824647),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR04LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-4305441243766195,-3229080932824647),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-4305441243766195,-3229080932824647),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-4305441243766195,-3229080932824647),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR04LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-4305441243766195,-3229080932824647),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-4305441243766195,-3229080932824647),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]

theorem exactR04LRR : native3View.lookup (882,2600,0,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2600,0,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 6 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR04RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-4305441243766195,-3229080932824647),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR04RLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-4305441243766195,-3229080932824647),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-4305441243766195,-3229080932824647),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]

theorem exactR04RLR : native3View.lookup (882,2600,1,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2600,1,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-4305441243766195,-3229080932824647),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR04RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-4305441243766195,-3229080932824647),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-4305441243766195,-3229080932824647),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]

theorem exactR04RRR : native3View.lookup (882,2600,2,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2600,2,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 6 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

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

theorem source_R04 : hybridView.lookup (882,2600,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR05L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR05LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR05LRL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR05LRL : native3View.lookup (882,2622,0,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2622,0,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR05LRR : native3View.lookup (882,2622,1,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2622,1,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 1 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-4305441243766195,-3229080932824647),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (882,2622,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR06L : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR06LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-4305441243766195,-3229080932824647),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (882,2622,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR07L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR07LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done (.branch (0,1) .done .done)))

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR07LRL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR07LRL : native3View.lookup (882,2636,0,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2636,0,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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

def boxR07R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (882,2636,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR08L : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR08LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR08LRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR08LRL : native3View.lookup (882,2636,1,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2636,1,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 1 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR08RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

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

theorem source_R08 : hybridView.lookup (882,2636,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(10878787173485113,21757574346970226),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR09LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (0,3) .done .done) .done) .done)

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR09RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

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

theorem source_R09 : hybridView.lookup (882,2720,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR10RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR10RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR10RRL : native3View.lookup (882,2722,0,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2722,0,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 1 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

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

theorem source_R10 : hybridView.lookup (882,2722,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR11LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR11LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR11LLL : native3View.lookup (882,2722,1,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2722,1,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 11, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) .done .done))

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 1 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 8, 5]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR11RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR11RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR11RLL : native3View.lookup (882,2722,2,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2722,2,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR11RLR : native3View.lookup (882,2722,3,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2722,3,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 1 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR11RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 8, 5]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,0) (.branch (2,3) (.branch (0,3) .done .done) .done) .done)) .done)

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR11RRR : native3View.lookup (882,2722,4,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2722,4,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 1 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (882,2722,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR12LL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR12LLL : Box := [(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR12LLL : native3View.lookup (882,2722,5,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2722,5,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (0,1) .done .done) .done)

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 1 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR12RL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR12RLL : Box := [(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR12RLL : native3View.lookup (882,2722,6,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2722,6,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR12RLR : native3View.lookup (882,2722,7,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2722,7,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 1 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR12RRL : Box := [(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR12RRL : native3View.lookup (882,2722,8,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2722,8,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR12RRR : native3View.lookup (882,2722,9,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2722,9,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 1 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (882,2722,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR13LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (0,0) .done .done) .done))

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (882,2722,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR14LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR14LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR14LLL : native3View.lookup (882,2722,10,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2722,10,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR14LLR : native3View.lookup (882,2722,11,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2722,11,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 1 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR14LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR14LRL : native3View.lookup (882,2722,12,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2722,12,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR14LRR : native3View.lookup (882,2722,13,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2722,13,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 1 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR14RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR14RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR14RLL : native3View.lookup (882,2722,14,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2722,14,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 1 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 8, 5]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (882,2722,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR15LL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR15LLL : Box := [(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR15LLL : native3View.lookup (882,2722,15,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2722,15,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR15LLR : native3View.lookup (882,2722,16,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2722,16,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 1 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR15LRL : Box := [(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR15LRL : native3View.lookup (882,2722,17,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2722,17,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR15LRR : native3View.lookup (882,2722,18,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2722,18,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 1 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR15RL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 8, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 8]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (882,2722,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0882B010
