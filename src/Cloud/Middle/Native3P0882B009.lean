import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0882B009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR00L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR00LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR00LLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

theorem exactR00LLL : native3View.lookup (882,2298,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2298,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 5]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR00RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR00RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR00RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

theorem exactR00RRL : native3View.lookup (882,2298,1,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2298,1,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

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

theorem source_R00 : hybridView.lookup (882,2298,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,73100456770960552),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR01L : Box := [(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR01LL : Box := [(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR01LLL : Box := [(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR01LRL : Box := [(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

theorem exactR01LRL : native3View.lookup (882,2298,2,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2298,2,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 11, 8, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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

def boxR01R : Box := [(70742377520284405,73100456770960552),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR01RL : Box := [(70742377520284405,73100456770960552),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR01RLL : Box := [(70742377520284405,73100456770960552),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(70742377520284405,73100456770960552),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 11, 8, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(70742377520284405,73100456770960552),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 11, 8, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R01 : hybridView.lookup (882,2298,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR02L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR02LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR02LLL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 5]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR02RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR02RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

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

theorem source_R02 : hybridView.lookup (882,2299,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,75458536021636699),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR03L : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR03LL : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR03LLL : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR03LRL : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 11, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 11, 8, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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

def boxR03R : Box := [(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 11, 8, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (882,2299,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR04L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR04LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR04LLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR04RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR04RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

theorem exactR04RLL : native3View.lookup (882,2305,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2305,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR04RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

theorem exactR04RRL : native3View.lookup (882,2305,1,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2305,1,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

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

theorem source_R04 : hybridView.lookup (882,2305,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,73100456770960552),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR05L : Box := [(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR05LL : Box := [(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 8, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 8, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,73100456770960552),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 8, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (882,2305,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR06L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR06LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR06LLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR06RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR06RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

theorem exactR06RLL : native3View.lookup (882,2311,0,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2311,0,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR06RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

theorem exactR06RRL : native3View.lookup (882,2311,1,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2311,1,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 6 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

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

theorem source_R06 : hybridView.lookup (882,2311,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,73100456770960552),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR07L : Box := [(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR07LL : Box := [(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 8, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,73100456770960552),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 8, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (882,2311,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR08L : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR08LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR08RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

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

theorem source_R08 : hybridView.lookup (882,2330,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(19037877553598947,19717801751941766),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR09L : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(19037877553598947,19717801751941766),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(19037877553598947,19717801751941766),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (882,2332,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,12379916066049770),(19037877553598947,19717801751941766),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR10L : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,12379916066049770),(19037877553598947,19717801751941766),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,12379916066049770),(19037877553598947,19717801751941766),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 8, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (882,2336,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR11L : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR11LL : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (2,1) (.branch (2,3) .done (.branch (0,1) .done (.branch (0,0) .done .done))) .done) .done)

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR11LRL : Box := [(73100456770960552,75458536021636699),(353711887601422013,357249006477436233),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

theorem exactR11LRL : native3View.lookup (882,2350,0,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2350,0,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(73100456770960552,75458536021636699),(357249006477436233,360786125353450453),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 1 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR11RL : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR11RLL : Box := [(73100456770960552,75458536021636699),(353711887601422013,357249006477436233),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

theorem exactR11RLL : native3View.lookup (882,2350,1,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2350,1,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(73100456770960552,75458536021636699),(357249006477436233,360786125353450453),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 1 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR11RRL : Box := [(73100456770960552,75458536021636699),(353711887601422013,357249006477436233),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(73100456770960552,75458536021636699),(357249006477436233,360786125353450453),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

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

theorem source_R11 : hybridView.lookup (882,2350,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR12L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR12LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR12LLL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR12RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR12RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 6 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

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

theorem source_R12 : hybridView.lookup (882,2356,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,75458536021636699),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR13L : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR13LL : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (882,2356,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR14L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR14LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR14LLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

theorem exactR14LLL : native3View.lookup (882,2410,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2410,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨30750013143531264,[4, 12, 0, 6, 2, 7, 1, 11]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13360992548827392,[1, 3, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨3618280531073792,[0, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13568039390071296,[0, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨2694097259675136,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8066171164749056,[2, 1, 3, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 1 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR14LRL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨30750013143531264,[4, 12, 0, 6, 2, 7, 1, 11]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13360992548827392,[1, 3, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨3618280531073792,[0, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13568039390071296,[0, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨2694097259675136,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8066171164749056,[2, 1, 3, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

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

def boxR14R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨30750013143531264,[4, 12, 0, 6, 2, 7, 1, 11]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13360992548827392,[1, 3, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨3618280531073792,[0, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13568039390071296,[0, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨2694097259675136,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8066171164749056,[2, 1, 3, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (882,2410,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR15L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR15LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 11, 4, 5, 12]⟩,(.cut 4 9 true (.side 3 true) (.cut 0 2 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR15LRL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] (.branch (0,1) .done .done)

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]

theorem exactR15LRR : native3View.lookup (882,2506,0,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2506,0,0),boxR15LRR,exactR15LRR,hit⟩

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

def boxR15R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR15RL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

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

theorem source_R15 : hybridView.lookup (882,2506,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0882B009
