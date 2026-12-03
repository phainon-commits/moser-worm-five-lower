import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0882B007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR00L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR00RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR00RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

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

theorem source_R00 : hybridView.lookup (882,1887,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR01L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (882,1901,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR02L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR02LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨17960036233181184,[2, 1, 11, 5, 12, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨978512449788672,[5, 0, 6, 2, 7, 1, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1061998393137664,[1, 11, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨12869844902349312,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13881395060474368,[4, 12, 0, 6, 2, 7, 1, 3]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25305806998996736,[2, 1, 11, 3, 8, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR02LRL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

theorem exactR02LRL : native3View.lookup (882,1961,0,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,1961,0,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

theorem exactR02LRR : native3View.lookup (882,1961,1,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,1961,1,0),boxR02LRR,exactR02LRR,hit⟩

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

def boxR02R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨17960036233181184,[2, 1, 11, 5, 12, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨978512449788672,[5, 0, 6, 2, 7, 1, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1061998393137664,[1, 11, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨12869844902349312,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13881395060474368,[4, 12, 0, 6, 2, 7, 1, 3]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25305806998996736,[2, 1, 11, 3, 8, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (882,1961,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR03L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR03LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨1121312041906688,[1, 11, 3, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨11636942869356544,[4, 12, 0, 6, 2, 7, 1, 3]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1183990123208960,[2, 1, 11, 3, 5, 12, 0]⟩,(.cut 1 3 true (.side 11 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18279603021811968,[2, 1, 11, 5, 12, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24164871396087040,[2, 1, 11, 3, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15670874585556736,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done (.branch (1,3) .done .done)) .done)

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR03LRL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

theorem exactR03LRL : native3View.lookup (882,1985,0,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,1985,0,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

theorem exactR03LRR : native3View.lookup (882,1985,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,1985,1,0),boxR03LRR,exactR03LRR,hit⟩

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

def boxR03R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨1121312041906688,[1, 11, 3, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨11636942869356544,[4, 12, 0, 6, 2, 7, 1, 3]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1183990123208960,[2, 1, 11, 3, 5, 12, 0]⟩,(.cut 1 3 true (.side 11 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18279603021811968,[2, 1, 11, 5, 12, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24164871396087040,[2, 1, 11, 3, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15670874585556736,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (882,1985,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR04L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (882,2052,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR05L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR05LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR05LRL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

theorem exactR05LRL : native3View.lookup (882,2052,0,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2052,0,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR05RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR05RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

theorem exactR05RLR : native3View.lookup (882,2052,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2052,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR05RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R05 : hybridView.lookup (882,2052,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR06L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (882,2065,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR07L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR07LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR07LRL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5]⟩,.terminal⟩] .done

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

def boxR07R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR07RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR07RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

theorem exactR07RLR : native3View.lookup (882,2065,0,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2065,0,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR07RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R07 : hybridView.lookup (882,2065,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR08L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR08RL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5]⟩,.terminal⟩] .done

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

theorem source_R08 : hybridView.lookup (882,2076,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR09L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR09LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR09RL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5]⟩,.terminal⟩] .done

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

theorem source_R09 : hybridView.lookup (882,2091,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(12379916066049770,14148475504056880),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR10L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(12379916066049770,14148475504056880),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(12379916066049770,14148475504056880),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (882,2160,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(12379916066049770,14148475504056880),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR11L : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(12379916066049770,14148475504056880),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(12379916066049770,14148475504056880),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR11RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(12379916066049770,14148475504056880),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(12379916066049770,14148475504056880),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR11RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(12379916066049770,14148475504056880),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

theorem exactR11RRL : native3View.lookup (882,2160,0,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2160,0,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(12379916066049770,14148475504056880),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩] .done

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

theorem source_R11 : hybridView.lookup (882,2160,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR12L : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def boxR12RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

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

theorem source_R12 : hybridView.lookup (882,2198,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR13L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR13LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR13LLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

theorem exactR13LLL : native3View.lookup (882,2210,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2210,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR13RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR13RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

theorem exactR13RLL : native3View.lookup (882,2210,1,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2210,1,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR13RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

theorem exactR13RRL : native3View.lookup (882,2210,2,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,2210,2,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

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

theorem source_R13 : hybridView.lookup (882,2210,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,73100456770960552),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR14L : Box := [(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR14LL : Box := [(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR14LLL : Box := [(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 11, 8, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 11, 8, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,73100456770960552),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 11, 8, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (882,2210,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR15L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR15LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (882,2225,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0882B007
