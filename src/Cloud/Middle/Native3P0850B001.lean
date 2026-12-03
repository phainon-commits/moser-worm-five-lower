import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0850B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR00L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR00LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done (.branch (1,3) .done .done))) .done)

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR00RL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR00RLL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

theorem exactR00RLL : native3View.lookup (850,574,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(850,574,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

theorem exactR00RLR : native3View.lookup (850,574,1,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(850,574,1,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 1 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR00RRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

theorem exactR00RRL : native3View.lookup (850,574,2,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(850,574,2,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

theorem exactR00RRR : native3View.lookup (850,574,3,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(850,574,3,0),boxR00RRR,exactR00RRR,hit⟩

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

theorem source_R00 : hybridView.lookup (850,574,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(0,5439393586742556),(0,2152720621883097)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,5439393586742556),(0,2152720621883097)]

def boxR01LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,5439393586742556),(0,2152720621883097)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(0,2152720621883097)]

def boxR01RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

def boxR01RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

theorem exactR01RLL : native3View.lookup (850,629,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(850,629,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

theorem exactR01RLR : native3View.lookup (850,629,1,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(850,629,1,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(0,2152720621883097)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 5]⟩,.terminal⟩] .done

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

theorem source_R01 : hybridView.lookup (850,629,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR02LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (850,684,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,1076360310941548)]

def boxR03L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,1076360310941548)]

def boxR03RL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] (.branch (1,0) .done .done)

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

theorem source_R03 : hybridView.lookup (850,687,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,1076360310941548)]

def boxR04L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (1,3) .done .done))

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,1076360310941548)]

def boxR04RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (1,3) .done .done))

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

theorem source_R04 : hybridView.lookup (850,693,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def boxR05LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (850,694,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def boxR06L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def boxR06LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def boxR06LLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,1359848396685639),(0,1076360310941548)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def boxR06LRL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(0,1076360310941548)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

theorem exactR06LRR : native3View.lookup (850,698,0,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(850,698,0,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 6 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (850,698,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def boxR07L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (850,701,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,1076360310941548)]

def boxR08L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (850,710,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR09L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR09LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR09RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (850,752,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def boxR10L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (850,753,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def boxR11L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def boxR11LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (850,753,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(1076360310941548,2152720621883097)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(1076360310941548,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(1076360310941548,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (850,756,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(1076360310941548,2152720621883097)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(1076360310941548,2152720621883097)]

def boxR13LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(1076360310941548,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(1076360310941548,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(1076360310941548,2152720621883097)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (850,756,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def boxR14L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (850,761,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def boxR15LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def boxR15LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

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

def boxR15R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (850,767,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0850B001
