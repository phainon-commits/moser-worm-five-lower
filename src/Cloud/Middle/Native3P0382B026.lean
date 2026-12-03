import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B026
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR00L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR00LL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR00LRL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR00RL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def boxR00RLL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(0,2152720621883097)]

theorem exactR00RLL : native3View.lookup (382,3772,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3772,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(9687242798473936,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR00RRL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,3772,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,3772,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR02L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR02LL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def boxR02LLL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(0,2152720621883097)]

theorem exactR02LLL : native3View.lookup (382,3772,1,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3772,1,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(9687242798473936,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 4, 7]⟩,.terminal⟩] (.branch (2,3) (.branch (1,1) .done .done) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,3772,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03LL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR03LLL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,3772,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,4759469388399736),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,4759469388399736),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,4759469388399736),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,4759469388399736),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR04RLL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,4759469388399736),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR04RLL : native3View.lookup (382,3773,2,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3773,2,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,4759469388399736),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR04RLR : native3View.lookup (382,3773,3,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3773,3,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,4759469388399736),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,4759469388399736),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,4759469388399736),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR04RRR : native3View.lookup (382,3773,4,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3773,4,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 6 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,3773,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,4759469388399736),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR05L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,4759469388399736),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR05LL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,4759469388399736),(8610882487532388,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def boxR05LLL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,4759469388399736),(8610882487532388,9687242798473936),(0,1359848396685639),(0,2152720621883097)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,4759469388399736),(9687242798473936,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

theorem exactR05LLR : native3View.lookup (382,3773,5,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3773,5,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,4759469388399736),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,4759469388399736),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR05RL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,4759469388399736),(8610882487532388,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def boxR05RLL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,4759469388399736),(8610882487532388,9687242798473936),(0,1359848396685639),(0,2152720621883097)]

theorem exactR05RLL : native3View.lookup (382,3773,6,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3773,6,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,4759469388399736),(9687242798473936,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,4759469388399736),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,3773,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def boxR06L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(0,2152720621883097)]

def boxR06LL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(0,1076360310941548)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR06LRL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR06LRL : native3View.lookup (382,3775,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3775,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨3835160261208064,[4, 7, 12, 0, 9, 8, 2, 3, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 2 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨21420749597656320,[7, 0, 9, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨4849635428040960,[7, 0, 8, 3, 1, 11, 4]⟩,.terminal⟩,⟨⟨10821301833121280,[7, 0, 9, 2, 3, 1, 11, 4]⟩,.terminal⟩,⟨⟨31130746917901312,[4, 7, 12, 0, 9, 8, 2, 5, 3, 1]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 3 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(9687242798473936,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def boxR06RL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(9687242798473936,10763603109415485),(0,1359848396685639),(0,1076360310941548)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(9687242798473936,10763603109415485),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR06RRL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(9687242798473936,10763603109415485),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR06RRL : native3View.lookup (382,3775,1,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3775,1,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(9687242798473936,10763603109415485),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR06RRR : native3View.lookup (382,3775,2,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3775,2,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,3775,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR07LL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨3835160261208064,[4, 7, 12, 0, 9, 8, 2, 3, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 2 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨21420749597656320,[7, 0, 9, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨4849635428040960,[7, 0, 8, 3, 1, 11, 4]⟩,.terminal⟩,⟨⟨10821301833121280,[7, 0, 9, 2, 3, 1, 11, 4]⟩,.terminal⟩,⟨⟨31130746917901312,[4, 7, 12, 0, 9, 8, 2, 5, 3, 1]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 3 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (0,1) .done (.branch (0,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (1,1) .done .done) .done)))) .done)

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR07RLL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR07RLL : native3View.lookup (382,3775,3,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3775,3,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR07RLR : native3View.lookup (382,3775,4,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3775,4,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 1 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(9687242798473936,10763603109415485),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,3775,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(11558711371827932,12238635570170752),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(11558711371827932,12238635570170752),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done .done))

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR08RLL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR08RLL : native3View.lookup (382,3777,3,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3777,3,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR08RLR : native3View.lookup (382,3777,4,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3777,4,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR08RRR : native3View.lookup (382,3777,5,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3777,5,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 6 hit with left | right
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

theorem source_R08 : hybridView.lookup (382,3777,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(11558711371827932,12238635570170752),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(11558711371827932,12238635570170752),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR09LL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(11558711371827932,12238635570170752),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR09LLL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(11558711371827932,12238635570170752),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR09LLL : native3View.lookup (382,3777,8,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3777,8,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(11558711371827932,12238635570170752),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR09LLR : native3View.lookup (382,3777,9,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3777,9,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(11558711371827932,12238635570170752),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(11558711371827932,12238635570170752),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,3777,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR10L : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR10LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨7166002631089920,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨35347421197883392,[7, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨1129864658304768,[7, 0, 8, 2, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1881488379214080,[8, 3, 1, 11, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨10366816510421504,[7, 0, 9, 8, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16166000661014272,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨7166002631089920,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨35347421197883392,[7, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨1129864658304768,[7, 0, 8, 2, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1881488379214080,[8, 3, 1, 11, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨10366816510421504,[7, 0, 9, 8, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16166000661014272,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,3778,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR11LLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨7166002631089920,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨35347421197883392,[7, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨1129864658304768,[7, 0, 8, 2, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1881488379214080,[8, 3, 1, 11, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨10366816510421504,[7, 0, 9, 8, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16166000661014272,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,0) (.branch (1,3) .done (.branch (2,3) (.branch (1,0) .done (.branch (0,1) .done (.branch (0,3) (.branch (0,0) .done .done) .done))) .done)) .done)

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 4 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨7166002631089920,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨35347421197883392,[7, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨1129864658304768,[7, 0, 8, 2, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1881488379214080,[8, 3, 1, 11, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨10366816510421504,[7, 0, 9, 8, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16166000661014272,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨7166002631089920,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨35347421197883392,[7, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨1129864658304768,[7, 0, 8, 2, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1881488379214080,[8, 3, 1, 11, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨10366816510421504,[7, 0, 9, 8, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16166000661014272,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,3778,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨7166002631089920,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨35347421197883392,[7, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨1129864658304768,[7, 0, 8, 2, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1881488379214080,[8, 3, 1, 11, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨10366816510421504,[7, 0, 9, 8, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16166000661014272,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR12RLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨7166002631089920,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨35347421197883392,[7, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨1129864658304768,[7, 0, 8, 2, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1881488379214080,[8, 3, 1, 11, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨10366816510421504,[7, 0, 9, 8, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16166000661014272,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,0) (.branch (1,0) .done (.branch (1,3) (.branch (2,3) .done (.branch (0,1) .done (.branch (0,3) .done .done))) .done)) .done)

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR12RLR : native3View.lookup (382,3778,1,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3778,1,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 4 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨7166002631089920,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨35347421197883392,[7, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨1129864658304768,[7, 0, 8, 2, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1881488379214080,[8, 3, 1, 11, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨10366816510421504,[7, 0, 9, 8, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16166000661014272,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,3778,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR13L : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(0,1359848396685639),(0,2152720621883097)]

def boxR13LL : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(0,1359848396685639),(0,1076360310941548)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR13LRL : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR13LRR : native3View.lookup (382,3782,0,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3782,0,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 2 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR13RL : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def boxR13RRL : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

theorem exactR13RRR : native3View.lookup (382,3782,1,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3782,1,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 2 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,3782,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR14L : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9149062643003162),(0,1359848396685639),(0,2152720621883097)]

def boxR14LL : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9149062643003162),(0,1359848396685639),(0,1076360310941548)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9149062643003162),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR14LRL : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9149062643003162),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR14LRL : native3View.lookup (382,3783,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3783,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9149062643003162),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR14LRR : native3View.lookup (382,3783,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3783,1,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 2 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9149062643003162),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR14RL : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9149062643003162),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9149062643003162),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def boxR14RRL : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9149062643003162),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

theorem exactR14RRL : native3View.lookup (382,3783,2,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3783,2,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9149062643003162),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

theorem exactR14RRR : native3View.lookup (382,3783,3,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3783,3,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,3783,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR15L : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(0,1359848396685639),(0,2152720621883097)]

def boxR15LL : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(0,1359848396685639),(0,1076360310941548)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR15LRL : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR15LRL : native3View.lookup (382,3787,0,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3787,0,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(8842797190035550,10611356628042660),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 2 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,3787,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B026
