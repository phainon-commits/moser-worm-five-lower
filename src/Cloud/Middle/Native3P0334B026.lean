import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0334B026
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR00L : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00LL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,3537118876014220),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4, 7, 12]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RLL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,3537118876014220),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00RRL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,3537118876014220),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR00RRR : native3View.lookup (334,922,0,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,922,0,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 2 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (334,922,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR01L : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR01RLL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01RLL : native3View.lookup (334,922,1,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,922,1,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01RRL : native3View.lookup (334,922,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,922,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (334,922,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨62519523973929984,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9538070063997952,[7, 0, 2, 5, 1, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02LRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 8 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨62519523973929984,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9538070063997952,[7, 0, 2, 5, 1, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR02RRL : native3View.lookup (334,932,0,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,932,0,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR02RRR : native3View.lookup (334,932,1,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,932,1,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (334,932,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨62519523973929984,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9538070063997952,[7, 0, 2, 5, 1, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.rotate 6 .terminal)⟩] (.branch (2,1) .done (.branch (1,0) .done (.branch (0,0) .done .done)))

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR03RRR : native3View.lookup (334,932,2,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,932,2,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (334,932,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04LL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04LLL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR04LLL : native3View.lookup (334,933,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,933,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04LLR : native3View.lookup (334,933,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,933,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04LRL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04LRR : native3View.lookup (334,933,2,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,933,2,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RLL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04RLL : native3View.lookup (334,933,3,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,933,3,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RLR : native3View.lookup (334,933,4,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,933,4,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RRL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04RRL : native3View.lookup (334,933,5,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,933,5,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RRR : native3View.lookup (334,933,6,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,933,6,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (334,933,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,0) .done (.branch (1,0) .done .done))

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done))

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RLL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR05RLL : native3View.lookup (334,933,7,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,933,7,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RLR : native3View.lookup (334,933,8,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,933,8,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RRL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR05RRL : native3View.lookup (334,933,9,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,933,9,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RRR : native3View.lookup (334,933,10,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,933,10,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 3 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (334,933,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR06L : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR06RL : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨21681762654848000,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15931208995998720,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13198308885805824,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10983809293916928,[5, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5161273741582848,[7, 0, 2, 5, 1, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5101230465775616,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (334,934,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,14148475504056880),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR07LL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR07LRL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 2, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 3 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR07RL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12]⟩,.terminal⟩] (.branch (2,0) .done .done)

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR07RRL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

theorem exactR07RRL : native3View.lookup (334,941,0,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,941,0,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 3 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (334,941,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,14148475504056880),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR08LL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08LLL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR08LLL : native3View.lookup (334,941,1,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,941,1,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR08LLR : native3View.lookup (334,941,2,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,941,2,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 3 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR08LRL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR08LRL : native3View.lookup (334,941,3,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,941,3,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR08LRR : native3View.lookup (334,941,4,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,941,4,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 3 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR08RL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RRL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR08RRL : native3View.lookup (334,941,5,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,941,5,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR08RRR : native3View.lookup (334,941,6,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,941,6,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 3 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (334,941,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,14148475504056880),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR09LL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR09LLL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR09LLL : native3View.lookup (334,941,7,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,941,7,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 11, 4, 12, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 3 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR09LRL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,8610882487532388)]

theorem exactR09LRL : native3View.lookup (334,941,8,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,941,8,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,0) .done (.branch (2,3) .done .done)) .done)

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 3 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR09RL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR09RLL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR09RLL : native3View.lookup (334,941,9,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,941,9,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 3 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR09RRL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 3 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (334,941,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(14148475504056880,28296951008113761),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(14148475504056880,21222713256085320),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(14148475504056880,21222713256085320),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(14148475504056880,21222713256085320),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR10LRL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(14148475504056880,21222713256085320),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(21222713256085320,28296951008113761),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (334,941,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(8072702332061613,8610882487532388),(-2719696793371279,-1359848396685640),(9687242798473936,10225422953944710),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(8072702332061613,8610882487532388),(-2719696793371279,-1359848396685640),(9687242798473936,10225422953944710),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨9992949048669184,[7, 0, 9, 2, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15173727383497216,[2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6833901671798784,[4, 7, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22966401490851072,[2, 1, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨17090614443111680,[7, 0, 9, 8, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(8072702332061613,8610882487532388),(-2719696793371279,-1359848396685640),(9687242798473936,10225422953944710),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (334,950,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,4759469388399736),(7534522176590839,8072702332061613),(-1359848396685640,-679924198342820),(9687242798473936,10225422953944710),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(7534522176590839,8072702332061613),(-1359848396685640,-679924198342820),(9687242798473936,10225422953944710),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(7534522176590839,8072702332061613),(-1359848396685640,-679924198342820),(9687242798473936,10225422953944710),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(7534522176590839,8072702332061613),(-1359848396685640,-679924198342820),(9687242798473936,10225422953944710),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR12LRL : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(7534522176590839,8072702332061613),(-1359848396685640,-679924198342820),(9687242798473936,10225422953944710),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(7534522176590839,8072702332061613),(-1359848396685640,-679924198342820),(9687242798473936,10225422953944710),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 8 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(4079545190056917,4759469388399736),(7534522176590839,8072702332061613),(-1359848396685640,-679924198342820),(9687242798473936,10225422953944710),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (334,966,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,7074237752028440),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,-679924198342820),(9687242798473936,10225422953944710),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,3537118876014220),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,-679924198342820),(9687242798473936,10225422953944710),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,-679924198342820),(9687242798473936,10225422953944710),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (334,968,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,-679924198342820),(9687242798473936,10225422953944710),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,-679924198342820),(9687242798473936,10225422953944710),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14LL : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,-679924198342820),(9687242798473936,10225422953944710),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,-679924198342820),(9687242798473936,10225422953944710),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR14LRL : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,-679924198342820),(9687242798473936,10225422953944710),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,-679924198342820),(9687242798473936,10225422953944710),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,-679924198342820),(9687242798473936,10225422953944710),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (334,968,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR15L : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,3537118876014220),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨27071899440687616,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨786006831344384,[7, 0, 9, 2, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22647540526843136,[4, 7, 12, 0, 9, 2, 1, 6]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨21552147239052800,[7, 0, 9, 8, 2, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (334,975,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0334B026
