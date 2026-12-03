import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0880B167
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(12379916066049770,14148475504056880),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(12379916066049770,14148475504056880),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(12379916066049770,14148475504056880),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(12379916066049770,14148475504056880),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR00LRL : Box := [(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(12379916066049770,14148475504056880),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

theorem exactR00LRL : native3View.lookup (880,17019,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17019,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(68384298269608258,70742377520284405),(350174768725407793,353711887601422013),(12379916066049770,14148475504056880),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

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

def boxR00R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(12379916066049770,14148475504056880),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (880,17019,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR01RL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR01RLL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

theorem exactR01RLR : native3View.lookup (880,17035,0,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17035,0,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R01 : hybridView.lookup (880,17035,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR02LL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR02RL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 5]⟩,.terminal⟩] .done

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

theorem source_R02 : hybridView.lookup (880,17035,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(68384298269608258,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR03LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR03LLL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

theorem exactR03LLL : native3View.lookup (880,17039,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17039,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

theorem exactR03LLR : native3View.lookup (880,17039,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17039,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR03LRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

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

def boxR03R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR03RL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR03RLL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

theorem exactR03RLL : native3View.lookup (880,17039,2,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17039,2,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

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

theorem source_R03 : hybridView.lookup (880,17039,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR04LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR04LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

theorem exactR04LRR : native3View.lookup (880,17041,0,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17041,0,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 6 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR04RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR04RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

theorem exactR04RRR : native3View.lookup (880,17041,1,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17041,1,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 6 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (880,17041,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR05LL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR05LRL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

theorem exactR05LRR : native3View.lookup (880,17041,2,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17041,2,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR05RL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR05RRL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

theorem exactR05RRR : native3View.lookup (880,17041,3,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17041,3,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 6 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 4 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (880,17041,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR06LL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR06LLL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 4 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR06RL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR06RLL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

theorem exactR06RLR : native3View.lookup (880,17041,5,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17041,5,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 4 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (880,17041,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,68384298269608258),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def boxR07L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def boxR07LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def boxR07LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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

def boxR07R : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def boxR07RL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def boxR07RLL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

theorem exactR07RLR : native3View.lookup (880,17045,0,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17045,0,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def boxR07RRL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

theorem exactR07RRR : native3View.lookup (880,17045,1,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17045,1,0),boxR07RRR,exactR07RRR,hit⟩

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

theorem source_R07 : hybridView.lookup (880,17045,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(68384298269608258,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR08L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR08LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR08LLL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

theorem exactR08LLL : native3View.lookup (880,17088,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17088,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR08LRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

theorem exactR08LRL : native3View.lookup (880,17088,1,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17088,1,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 6 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR08RL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR08RLL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

theorem exactR08RLL : native3View.lookup (880,17088,2,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17088,2,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR08RRL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

theorem exactR08RRL : native3View.lookup (880,17088,3,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17088,3,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 6 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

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

theorem source_R08 : hybridView.lookup (880,17088,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR09LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR09LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

theorem exactR09LRR : native3View.lookup (880,17091,0,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17091,0,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 4 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR09RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR09RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

theorem exactR09RRR : native3View.lookup (880,17091,1,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17091,1,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 6 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 4 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (880,17091,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR10LL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR10LRL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

theorem exactR10LRR : native3View.lookup (880,17091,2,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17091,2,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR10RL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR10RRL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

theorem exactR10RRR : native3View.lookup (880,17091,3,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17091,3,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 4 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (880,17091,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR11RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR11RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

theorem exactR11RLR : native3View.lookup (880,17091,4,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17091,4,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 4 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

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

theorem source_R11 : hybridView.lookup (880,17091,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR12LL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR12LLL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 4 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR12RL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR12RLL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

theorem exactR12RLR : native3View.lookup (880,17091,5,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17091,5,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 4 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R12 : hybridView.lookup (880,17091,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647)]

def boxR13L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647)]

def boxR13RL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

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

theorem source_R13 : hybridView.lookup (880,17142,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647)]

def boxR14L : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647)]

def boxR14LL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 11]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 11, 8, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (880,17142,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(68384298269608258,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR15L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR15LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR15LRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

theorem exactR15LRL : native3View.lookup (880,17189,0,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17189,0,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

theorem exactR15LRR : native3View.lookup (880,17189,1,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17189,1,0),boxR15LRR,exactR15LRR,hit⟩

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

def boxR15R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR15RL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR15RRL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

theorem exactR15RRL : native3View.lookup (880,17189,2,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,17189,2,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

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

theorem source_R15 : hybridView.lookup (880,17189,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0880B167
