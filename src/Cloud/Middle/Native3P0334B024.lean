import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0334B024
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(2719696793371278,3399620991714097),(7534522176590839,8610882487532388),(-2039772595028460,-1359848396685640),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR00L : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(7534522176590839,8610882487532388),(-2039772595028460,-1359848396685640),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨29997970301696256,[7, 0, 8, 2, 3, 10, 1, 11, 4]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 4 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨28851545303549696,[4, 7, 12, 0, 9, 8, 3, 10, 1]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨11791017181947392,[4, 7, 12, 0, 9, 8, 2, 3, 10, 1]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨1417061250734592,[1, 4, 7, 12, 0, 8, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(2719696793371278,3399620991714097),(7534522176590839,8610882487532388),(-2039772595028460,-1359848396685640),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (334,884,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR01L : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01LL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01LLL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR01LLR : native3View.lookup (334,887,0,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,887,0,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4, 7, 12]⟩,.terminal⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR01RLL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01RLR : native3View.lookup (334,887,1,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,887,1,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01RRL : native3View.lookup (334,887,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,887,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01RRR : native3View.lookup (334,887,3,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,887,3,0),boxR01RRR,exactR01RRR,hit⟩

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

theorem source_R01 : hybridView.lookup (334,887,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR02RLL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR02RLL : native3View.lookup (334,887,4,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,887,4,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR02RLR : native3View.lookup (334,887,5,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,887,5,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02RRL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR02RRL : native3View.lookup (334,887,6,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,887,6,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (334,887,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03LLL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,3537118876014220),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR03LLR : native3View.lookup (334,891,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,891,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03LRL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,3537118876014220),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03LRL : native3View.lookup (334,891,1,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,891,1,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR03RLL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,3537118876014220),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done .done))

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR03RLR : native3View.lookup (334,891,2,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,891,2,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,3537118876014220),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR03RRL : native3View.lookup (334,891,3,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,891,3,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR03RRR : native3View.lookup (334,891,4,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,891,4,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (334,891,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,0) .done (.branch (0,3) (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (2,1) .done .done))) .done) .done))

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR04RLL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04RLL : native3View.lookup (334,891,5,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,891,5,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04RLR : native3View.lookup (334,891,6,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,891,6,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RRL : native3View.lookup (334,891,7,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,891,7,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (334,891,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05LLL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨30793786442837760,[7, 0, 8, 5, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨17650351299873024,[7, 12, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12839199426860544,[7, 0, 9, 8, 5, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨5566060640316416,[7, 0, 2, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨5208196228040192,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (1,3) .done .done))

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05LRL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05LRL : native3View.lookup (334,892,0,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,892,0,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨30793786442837760,[7, 0, 8, 5, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨17650351299873024,[7, 12, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12839199426860544,[7, 0, 9, 8, 5, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨5566060640316416,[7, 0, 2, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨5208196228040192,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (1,3) .done .done))

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 2 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR05RLL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (2,3) .done (.branch (1,1) (.branch (2,1) .done .done) .done))

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨30793786442837760,[7, 0, 8, 5, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨17650351299873024,[7, 12, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12839199426860544,[7, 0, 9, 8, 5, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨5566060640316416,[7, 0, 2, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨5208196228040192,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (1,3) .done .done))

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RRL : native3View.lookup (334,892,1,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,892,1,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨30793786442837760,[7, 0, 8, 5, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨17650351299873024,[7, 12, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12839199426860544,[7, 0, 9, 8, 5, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨5566060640316416,[7, 0, 2, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨5208196228040192,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (1,3) .done .done))

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 2 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (334,892,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06LLL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,3537118876014220),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR06LLR : native3View.lookup (334,893,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,893,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 2 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LRL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,3537118876014220),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,0) .done (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)))) .done)

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 2 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR06RLL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,3537118876014220),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done (.branch (2,0) .done .done))) .done)

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR06RLR : native3View.lookup (334,893,1,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,893,1,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,3537118876014220),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR06RRL : native3View.lookup (334,893,2,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,893,2,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR06RRR : native3View.lookup (334,893,3,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,893,3,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (334,893,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,0) .done .done)

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR07RLL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR07RLL : native3View.lookup (334,893,4,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,893,4,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR07RRL : native3View.lookup (334,893,5,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,893,5,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (334,893,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR08L : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08LL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08LLL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR08LLR : native3View.lookup (334,896,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,896,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08LRL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 2 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR08RLL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR08RLR : native3View.lookup (334,896,1,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,896,1,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR08RRL : native3View.lookup (334,896,2,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,896,2,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR08RRR : native3View.lookup (334,896,3,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,896,3,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (334,896,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR09L : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR09RLL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR09RLL : native3View.lookup (334,896,4,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,896,4,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR09RRL : native3View.lookup (334,896,5,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,896,5,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 11, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 2 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (334,896,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(0,7074237752028440),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(0,3537118876014220),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4, 7, 12]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (334,899,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(0,7074237752028440),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(0,3537118876014220),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR11RLL : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR11RLL : native3View.lookup (334,899,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,899,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7, 12]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR11RRL : native3View.lookup (334,899,1,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,899,1,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (334,899,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,14148475504056880),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR12L : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR12LL : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR12LLL : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

theorem exactR12LLR : native3View.lookup (334,899,2,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,899,2,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-1359848396685640,0),(0,2152720621883097)]

def boxR12LRL : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-1359848396685640,0),(0,1076360310941548)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR12LRR : native3View.lookup (334,899,3,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,899,3,0),boxR12LRR,exactR12LRR,hit⟩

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

def boxR12R : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(10611356628042660,14148475504056880),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (334,899,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,14148475504056880),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13LL : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR13LLL : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR13LLL : native3View.lookup (334,899,4,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,899,4,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR13LRL : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR13LRL : native3View.lookup (334,899,5,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,899,5,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 8 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(10611356628042660,14148475504056880),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (334,899,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(0,7074237752028440),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(0,3537118876014220),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (334,900,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,14148475504056880),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10225422953944710),(-2719696793371279,0),(0,2152720621883097)]

def boxR15L : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10225422953944710),(-2719696793371279,0),(0,2152720621883097)]

def boxR15LL : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10225422953944710),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR15LLL : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10225422953944710),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10225422953944710),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10225422953944710),(-1359848396685640,0),(0,2152720621883097)]

def boxR15LRL : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10225422953944710),(-1359848396685640,0),(0,1076360310941548)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10225422953944710),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 4, 7]⟩,(.rotate 6 .terminal)⟩] (.branch (2,1) .done (.branch (0,1) .done (.branch (1,1) .done .done)))

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(10611356628042660,14148475504056880),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10225422953944710),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (334,900,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0334B024
