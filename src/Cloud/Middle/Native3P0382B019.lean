import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B019
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR00L : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR00LL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR00LLL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(0,1076360310941548)]

theorem exactR00LLL : native3View.lookup (382,3677,8,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3677,8,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

theorem exactR00LLR : native3View.lookup (382,3677,9,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3677,9,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,0) .done .done))

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,3677,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR01LLL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

theorem exactR01LLL : native3View.lookup (382,3677,10,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3677,10,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 3, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

theorem exactR01LRL : native3View.lookup (382,3677,11,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3677,11,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 6, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,3677,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR02L : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def boxR02LL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(0,1359848396685639),(0,2152720621883097)]

def boxR02LLL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(0,1359848396685639),(0,1076360310941548)]

theorem exactR02LLL : native3View.lookup (382,3678,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3678,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR02LLR : native3View.lookup (382,3678,1,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3678,1,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR02RL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR02RLL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

theorem exactR02RLR : native3View.lookup (382,3678,2,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3678,2,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR02RRL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done (.branch (1,3) .done .done))) .done)

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,3678,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR03LL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03RLL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

theorem exactR03RLL : native3View.lookup (382,3678,3,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3678,3,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,3678,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR04L : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR04LL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR04LLL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

theorem exactR04LLR : native3View.lookup (382,3678,4,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3678,4,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR04RL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR04RLL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(4079545190056917,5439393586742556),(1076360310941548,2152720621883097)]

theorem exactR04RLR : native3View.lookup (382,3678,5,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3678,5,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,3678,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR05L : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def boxR05LL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(0,1359848396685639),(0,2152720621883097)]

def boxR05LLL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(0,1359848396685639),(0,1076360310941548)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR05LLR : native3View.lookup (382,3679,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3679,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨39714063033602816,[6, 4, 7, 0, 8, 5, 3, 1]⟩,.terminal⟩,⟨⟨29475538441337600,[6, 4, 7, 0, 2, 5, 3, 1]⟩,.terminal⟩,⟨⟨2867992562987520,[4, 0, 2, 5, 3, 1, 6]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,3) .done .done))

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR05RL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR05RLL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

theorem exactR05RLR : native3View.lookup (382,3679,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3679,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨39714063033602816,[6, 4, 7, 0, 8, 5, 3, 1]⟩,.terminal⟩,⟨⟨29475538441337600,[6, 4, 7, 0, 2, 5, 3, 1]⟩,.terminal⟩,⟨⟨2867992562987520,[4, 0, 2, 5, 3, 1, 6]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,3) .done .done))

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,3679,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR06LL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR06LLL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR06LLL : native3View.lookup (382,3679,2,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3679,2,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨39714063033602816,[6, 4, 7, 0, 8, 5, 3, 1]⟩,.terminal⟩,⟨⟨29475538441337600,[6, 4, 7, 0, 2, 5, 3, 1]⟩,.terminal⟩,⟨⟨2867992562987520,[4, 0, 2, 5, 3, 1, 6]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,3) .done .done))

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06RLL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

theorem exactR06RLL : native3View.lookup (382,3679,3,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3679,3,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨39714063033602816,[6, 4, 7, 0, 8, 5, 3, 1]⟩,.terminal⟩,⟨⟨29475538441337600,[6, 4, 7, 0, 2, 5, 3, 1]⟩,.terminal⟩,⟨⟨2867992562987520,[4, 0, 2, 5, 3, 1, 6]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,3) .done .done))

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
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,3679,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR07L : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR07LL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR07LLL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

theorem exactR07LLR : native3View.lookup (382,3679,5,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3679,5,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨39714063033602816,[6, 4, 7, 0, 8, 5, 3, 1]⟩,.terminal⟩,⟨⟨29475538441337600,[6, 4, 7, 0, 2, 5, 3, 1]⟩,.terminal⟩,⟨⟨2867992562987520,[4, 0, 2, 5, 3, 1, 6]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,3) .done .done))

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR07RL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR07RLL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(4079545190056917,5439393586742556),(1076360310941548,2152720621883097)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨39714063033602816,[6, 4, 7, 0, 8, 5, 3, 1]⟩,.terminal⟩,⟨⟨29475538441337600,[6, 4, 7, 0, 2, 5, 3, 1]⟩,.terminal⟩,⟨⟨2867992562987520,[4, 0, 2, 5, 3, 1, 6]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,3) .done .done))

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,3679,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR08L : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def boxR08LL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(0,1359848396685639),(0,2152720621883097)]

def boxR08LLL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(0,1359848396685639),(0,1076360310941548)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR08LLR : native3View.lookup (382,3680,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3680,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 8 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def boxR08LRL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(0,1359848396685639),(0,1076360310941548)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 8 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR08RL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR08RLL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

theorem exactR08RLR : native3View.lookup (382,3680,1,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3680,1,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR08RRL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

theorem exactR08RRR : native3View.lookup (382,3680,2,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3680,2,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 8 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,3680,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR09LL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR09LRL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR09LRL : native3View.lookup (382,3680,3,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3680,3,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 8 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

theorem exactR09RLL : native3View.lookup (382,3680,4,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3680,4,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

theorem exactR09RRL : native3View.lookup (382,3680,5,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3680,5,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,3680,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(0,3537118876014220),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR10L : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(0,3537118876014220),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR10LL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(0,3537118876014220),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR10LLL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(0,3537118876014220),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(0,3537118876014220),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(0,3537118876014220),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR10LRL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(0,3537118876014220),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(0,3537118876014220),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 8 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(0,3537118876014220),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR10RL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(0,3537118876014220),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(0,3537118876014220),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,3680,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR11L : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR11LL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR11LLL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

theorem exactR11LLR : native3View.lookup (382,3680,6,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3680,6,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR11LRL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

theorem exactR11LRR : native3View.lookup (382,3680,7,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3680,7,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR11RL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR11RLL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(4079545190056917,5439393586742556),(0,1076360310941548)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(4079545190056917,5439393586742556),(1076360310941548,2152720621883097)]

theorem exactR11RLR : native3View.lookup (382,3680,8,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3680,8,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,3680,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR12LLL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

theorem exactR12LLL : native3View.lookup (382,3680,9,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3680,9,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR12LRL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

theorem exactR12LRL : native3View.lookup (382,3680,10,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3680,10,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(2152720621883097,3229080932824645)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 8 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,3680,5,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR13L : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def boxR13LL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(0,1359848396685639),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨17634712407955968,[4, 0, 9, 8, 3, 1, 6]⟩,.terminal⟩,⟨⟨21540837961355776,[4, 0, 9, 2, 5, 3, 1, 6]⟩,.terminal⟩,⟨⟨10588647238240256,[2, 3, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨3434398103212544,[4, 0, 8, 5, 3, 1, 6]⟩,.terminal⟩,⟨⟨18858998327163392,[2, 3, 1, 11, 6, 4, 12, 0]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,0) (.branch (2,3) (.branch (0,0) .done (.branch (0,3) (.branch (1,1) .done .done) .done)) .done) .done))

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def boxR13LRL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(0,1359848396685639),(0,1076360310941548)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR13LRR : native3View.lookup (382,3681,0,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3681,0,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 8 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR13RL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨17634712407955968,[4, 0, 9, 8, 3, 1, 6]⟩,.terminal⟩,⟨⟨21540837961355776,[4, 0, 9, 2, 5, 3, 1, 6]⟩,.terminal⟩,⟨⟨10588647238240256,[2, 3, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨3434398103212544,[4, 0, 8, 5, 3, 1, 6]⟩,.terminal⟩,⟨⟨18858998327163392,[2, 3, 1, 11, 6, 4, 12, 0]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,0) (.branch (2,3) (.branch (0,0) .done (.branch (0,3) (.branch (1,1) .done .done) .done)) .done) .done))

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR13RRL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

theorem exactR13RRR : native3View.lookup (382,3681,1,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3681,1,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,3681,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR14LL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨17634712407955968,[4, 0, 9, 8, 3, 1, 6]⟩,.terminal⟩,⟨⟨21540837961355776,[4, 0, 9, 2, 5, 3, 1, 6]⟩,.terminal⟩,⟨⟨10588647238240256,[2, 3, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨3434398103212544,[4, 0, 8, 5, 3, 1, 6]⟩,.terminal⟩,⟨⟨18858998327163392,[2, 3, 1, 11, 6, 4, 12, 0]⟩,.terminal⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (0,1) .done (.branch (2,0) .done (.branch (2,1) (.branch (1,1) .done .done) .done)))

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨17634712407955968,[4, 0, 9, 8, 3, 1, 6]⟩,.terminal⟩,⟨⟨21540837961355776,[4, 0, 9, 2, 5, 3, 1, 6]⟩,.terminal⟩,⟨⟨10588647238240256,[2, 3, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨3434398103212544,[4, 0, 8, 5, 3, 1, 6]⟩,.terminal⟩,⟨⟨18858998327163392,[2, 3, 1, 11, 6, 4, 12, 0]⟩,.terminal⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

theorem exactR14RRL : native3View.lookup (382,3681,2,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3681,2,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

theorem exactR14RRR : native3View.lookup (382,3681,3,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3681,3,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,3681,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(0,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12918559768513571,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR15L : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(0,3537118876014220),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12918559768513571,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12918559768513571,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR15RL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12918559768513571,13598483966856391),(8610882487532388,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def boxR15RLL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12918559768513571,13598483966856391),(8610882487532388,9687242798473936),(0,1359848396685639),(0,2152720621883097)]

theorem exactR15RLL : native3View.lookup (382,3683,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3683,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12918559768513571,13598483966856391),(9687242798473936,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12918559768513571,13598483966856391),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR15RRL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12918559768513571,13598483966856391),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR15RRL : native3View.lookup (382,3683,1,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3683,1,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12918559768513571,13598483966856391),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR15RRR : native3View.lookup (382,3683,2,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3683,2,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,3683,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B019
