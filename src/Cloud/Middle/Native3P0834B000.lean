import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0834B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR00L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR00LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done (.branch (0,1) .done (.branch (2,1) (.branch (0,3) (.branch (0,0) .done .done) .done) .done))) .done)

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(0,3537118876014220),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (834,103,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR01LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR01LLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR01LLL : native3View.lookup (834,103,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(834,103,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR01LLR : native3View.lookup (834,103,1,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(834,103,1,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(0,3537118876014220),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR01LRL : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(0,3537118876014220),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(0,3537118876014220),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR01LRR : native3View.lookup (834,103,2,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(834,103,2,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (834,103,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR02RL : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR02RLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR02RLL : native3View.lookup (834,121,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(834,121,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR02RLR : native3View.lookup (834,121,1,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(834,121,1,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 1 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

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

theorem source_R02 : hybridView.lookup (834,121,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-1359848396685640,0),(0,2152720621883097)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-1359848396685640,0),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-1359848396685640,0),(0,2152720621883097)]

def boxR03RL : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]

def boxR03RLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR03RLL : native3View.lookup (834,194,0,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(834,194,0,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-1359848396685640,0),(0,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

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

theorem source_R03 : hybridView.lookup (834,194,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(0,2152720621883097)]

def boxR04L : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(0,2152720621883097)]

def boxR04LL : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(0,2152720621883097)]

def boxR04RL : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR04RLL : Box := [(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(0,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04RLL : native3View.lookup (834,212,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(834,212,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04RLR : native3View.lookup (834,212,1,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(834,212,1,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 1 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]

def boxR04RRL : Box := [(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(0,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04RRL : native3View.lookup (834,212,2,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(834,212,2,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 1 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (834,212,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR05RL : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR05RLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR05RLL : native3View.lookup (834,213,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(834,213,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(0,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 1 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR05RRL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR05RRL : native3View.lookup (834,213,1,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(834,213,1,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(0,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 1 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (834,213,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(0,1359848396685639),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(0,1359848396685639),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]

def boxR06LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(0,1359848396685639),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]

def boxR06LLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(0,1359848396685639),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(0,2152720621883097)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(0,1359848396685639),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR06LLR : native3View.lookup (834,217,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(834,217,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(0,1359848396685639),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]

def boxR06LRL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(0,1359848396685639),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(0,2152720621883097)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(0,1359848396685639),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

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

def boxR06R : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(0,3537118876014220),(0,1359848396685639),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨6052360640518912,[0, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨48981162287999488,[2, 1, 11, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨11339667018778624,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨2539395880257024,[1, 3, 4, 12, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨3145008210373888,[4, 12, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (834,217,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR07L : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR07LL : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (1,3) .done .done))

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR07RL : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-2152720621883098,0),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR07RRL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(0,2719696793371278),(-2152720621883098,0),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR07RRL : native3View.lookup (834,228,0,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(834,228,0,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-2152720621883098,0),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 1 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (834,228,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR08LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR08LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR08LLL : native3View.lookup (834,272,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(834,272,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR08LLR : native3View.lookup (834,272,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(834,272,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR08LRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR08LRR : native3View.lookup (834,272,2,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(834,272,2,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 5, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (834,272,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(0,2719696793371278),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(0,538180155470774)]

def boxR09L : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,5305678314021330),(0,2719696793371278),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(0,538180155470774)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨11077050877327616,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨12584896372041472,[2, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨48395646788558848,[1, 11, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(0,2719696793371278),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(0,538180155470774)]

def boxR09RL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(0,2719696793371278),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(0,538180155470774)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨11077050877327616,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨12584896372041472,[2, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨48395646788558848,[1, 11, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(0,2719696793371278),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(0,538180155470774)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩] .done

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

theorem source_R09 : hybridView.lookup (834,415,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(68384298269608258,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,5305678314021330),(0,5439393586742556),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-679924198342820,0),(0,1076360310941548)]

def boxR10L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(0,5439393586742556),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-679924198342820,0),(0,1076360310941548)]

def boxR10LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(0,5439393586742556),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-679924198342820,0),(0,1076360310941548)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(0,5439393586742556),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-679924198342820,0),(0,1076360310941548)]

def boxR10LRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(0,2719696793371278),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-679924198342820,0),(0,1076360310941548)]

theorem exactR10LRL : native3View.lookup (834,420,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(834,420,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-679924198342820,0),(0,1076360310941548)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 3 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(0,5439393586742556),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-679924198342820,0),(0,1076360310941548)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (834,420,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(68384298269608258,70742377520284405),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(0,5439393586742556),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def boxR11L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(0,5439393586742556),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(0,5439393586742556),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (834,421,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(0,5439393586742556),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,0),(-1359848396685640,0),(0,1076360310941548)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(0,5439393586742556),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def boxR12LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,5439393586742556),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def boxR12LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,5439393586742556),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,5439393586742556),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

theorem exactR12LLR : native3View.lookup (834,467,0,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(834,467,0,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 5 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(0,5439393586742556),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,1076360310941548)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(0,5439393586742556),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-4305441243766195,0),(-1359848396685640,0),(0,1076360310941548)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (834,467,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,68384298269608258),(339563412097365133,353711887601422013),(0,3537118876014220),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR13L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR13LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(0,3537118876014220),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (834,538,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(0,2152720621883097)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(0,2152720621883097)]

def boxR14LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR14RLL : native3View.lookup (834,578,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(834,578,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 1 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R14 : hybridView.lookup (834,578,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-1359848396685640,0),(0,2152720621883097)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-1359848396685640,0),(0,2152720621883097)]

def boxR15LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-1359848396685640,0),(0,2152720621883097)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-1359848396685640,0),(0,2152720621883097)]

def boxR15RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-1359848396685640,0),(0,2152720621883097)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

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

theorem source_R15 : hybridView.lookup (834,646,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0834B000
