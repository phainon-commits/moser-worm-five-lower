import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0882B015
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,1076360310941548)]

def boxR00L : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,1076360310941548)]

def boxR00LL : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,1076360310941548)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,1076360310941548)]

def boxR00LRL : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(0,1076360310941548)]

theorem exactR00LRL : native3View.lookup (882,3878,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3878,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(0,1076360310941548)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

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

def boxR00R : Box := [(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,1076360310941548)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (882,3878,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR01L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR01RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR01RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(0,1076360310941548)]

theorem exactR01RLL : native3View.lookup (882,3891,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3891,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done .done)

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

theorem source_R01 : hybridView.lookup (882,3891,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR02L : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR02LL : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR02LLL : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(0,1076360310941548)]

theorem exactR02LLL : native3View.lookup (882,3891,1,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3891,1,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR02LRL : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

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

def boxR02R : Box := [(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (882,3891,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (2,1) .done .done) .done) .done)

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR03RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR03RLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR03RLL : native3View.lookup (882,3913,0,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3913,0,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 5 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR03RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR03RRL : native3View.lookup (882,3913,1,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3913,1,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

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

theorem source_R03 : hybridView.lookup (882,3913,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR04LL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR04LLL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR04LLL : native3View.lookup (882,3913,2,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3913,2,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR04LLR : native3View.lookup (882,3913,3,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3913,3,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR04LRL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR04LRL : native3View.lookup (882,3913,4,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3913,4,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR04LRR : native3View.lookup (882,3913,5,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3913,5,0),boxR04LRR,exactR04LRR,hit⟩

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

def boxR04R : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (1,3) (.branch (0,1) .done (.branch (0,3) .done (.branch (0,0) .done .done))) .done) .done) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (882,3913,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,1) (.branch (0,1) .done .done) .done))

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 8, 5]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (882,3956,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR06LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR06LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR06LLL : native3View.lookup (882,3956,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3956,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 8, 5]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (882,3956,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR07LL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR07LLL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR07LLL : native3View.lookup (882,3956,1,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3956,1,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR07LLR : native3View.lookup (882,3956,2,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3956,2,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 5 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) .done .done)))

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR07RL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 8, 5]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (882,3956,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 8, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 8, 5]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (882,3956,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR09LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR09LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR09LLL : native3View.lookup (882,3974,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3974,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR09LLR : native3View.lookup (882,3974,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3974,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR09LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR09LRL : native3View.lookup (882,3974,2,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3974,2,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR09LRR : native3View.lookup (882,3974,3,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3974,3,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR09RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR09RLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(10878787173485113,13598483966856391),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR09RLL : native3View.lookup (882,3974,4,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3974,4,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(13598483966856391,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR09RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(10878787173485113,13598483966856391),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR09RRL : native3View.lookup (882,3974,5,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3974,5,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(13598483966856391,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (882,3974,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR10L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done (.branch (1,0) (.branch (2,3) (.branch (1,3) .done .done) .done) .done))) .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (882,3974,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR11L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR11LL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR11LLL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR11LLL : native3View.lookup (882,3974,6,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3974,6,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR11LLR : native3View.lookup (882,3974,7,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3974,7,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 5 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR11RL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR11RLL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(10878787173485113,13598483966856391),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR11RLL : native3View.lookup (882,3974,8,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3974,8,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(13598483966856391,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR11RLR : native3View.lookup (882,3974,9,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3974,9,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 5 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (882,3974,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(0,10878787173485113),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 11, 4, 5]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR12RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR12RLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR12RLL : native3View.lookup (882,3976,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3976,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR12RLR : native3View.lookup (882,3976,1,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3976,1,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 1 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR12RRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR12RRL : native3View.lookup (882,3976,2,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3976,2,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR12RRR : native3View.lookup (882,3976,3,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3976,3,0),boxR12RRR,exactR12RRR,hit⟩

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

theorem source_R12 : hybridView.lookup (882,3976,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR13LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR13LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR13LLL : native3View.lookup (882,3976,4,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3976,4,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR13LLR : native3View.lookup (882,3976,5,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3976,5,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 1 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR13LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR13LRL : native3View.lookup (882,3976,6,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3976,6,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR13LRR : native3View.lookup (882,3976,7,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3976,7,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 1 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR13RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR13RRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR13RRL : native3View.lookup (882,3976,8,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3976,8,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR13RRR : native3View.lookup (882,3976,9,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3976,9,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 1 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (882,3976,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR14LL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR14LLL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR14LLL : native3View.lookup (882,3976,10,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(882,3976,10,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 1 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 8, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 8, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (882,3976,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(21077650148627406,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,9518938776799473),(0,1076360310941548)]

def boxR15L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(21077650148627406,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(8159090380113834,9518938776799473),(0,1076360310941548)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 3, 11, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(21077650148627406,21757574346970226),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,9518938776799473),(0,1076360310941548)]

def boxR15RL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(21077650148627406,21757574346970226),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(0,1076360310941548)]

def boxR15RLL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(21077650148627406,21757574346970226),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(0,1076360310941548)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 3, 11, 5]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(21077650148627406,21757574346970226),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(0,1076360310941548)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 3, 11, 5]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 1 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(21077650148627406,21757574346970226),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(0,1076360310941548)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 11, 5]⟩,.terminal⟩] .done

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

theorem source_R15 : hybridView.lookup (882,4006,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0882B015
