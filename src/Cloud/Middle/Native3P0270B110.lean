import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B110
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00LL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR00LLL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR00LLL : native3View.lookup (270,8677,1,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8677,1,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 8 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,8677,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 9]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR01RLL : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR01RLL : native3View.lookup (270,8678,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8678,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

theorem exactR01RRR : native3View.lookup (270,8678,1,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8678,1,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,8678,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR02LLL : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR02LLL : native3View.lookup (270,8678,2,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8678,2,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02LRL : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,8678,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨18236086638153728,[4, 7, 12, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12167757075801088,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15186196222459392,[7, 12, 9, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15410675212478976,[7, 12, 9, 2, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7672425629635584,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨3384453259399168,[7, 0, 2, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨18236086638153728,[4, 7, 12, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12167757075801088,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15186196222459392,[7, 12, 9, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15410675212478976,[7, 12, 9, 2, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7672425629635584,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨3384453259399168,[7, 0, 2, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) .done (.branch (1,0) .done (.branch (0,3) .done .done)))

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,8684,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨18236086638153728,[4, 7, 12, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12167757075801088,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15186196222459392,[7, 12, 9, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15410675212478976,[7, 12, 9, 2, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7672425629635584,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨3384453259399168,[7, 0, 2, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,8684,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(0,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(0,3537118876014220),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05LL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(0,3537118876014220),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(0,3537118876014220),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR05RLL : native3View.lookup (270,8694,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8694,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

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

theorem source_R05 : hybridView.lookup (270,8694,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR06LLL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR06LLL : native3View.lookup (270,8694,1,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8694,1,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LRL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR06LRL : native3View.lookup (270,8694,2,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8694,2,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 8 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,8694,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(0,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12918559768513574),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(0,3537118876014220),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12918559768513574),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 9]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12918559768513574),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12918559768513574),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR07RLL : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12918559768513574),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12918559768513574),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12918559768513574),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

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

theorem source_R07 : hybridView.lookup (270,8696,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,14148475504056880),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12918559768513574),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12918559768513574),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08LL : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12918559768513574),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR08LLL : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12918559768513574),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 1 6 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done))

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12918559768513574),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 8 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12918559768513574),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08LRL : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12918559768513574),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12918559768513574),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-13598483966856393,-12918559768513574),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,8696,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(0,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(0,3537118876014220),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 9]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR09RLL : native3View.lookup (270,8697,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8697,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

theorem exactR09RRR : native3View.lookup (270,8697,1,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8697,1,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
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

theorem source_R09 : hybridView.lookup (270,8697,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,14148475504056880),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10LL : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR10LLL : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR10LLL : native3View.lookup (270,8697,2,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8697,2,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10LRL : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,8697,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(-15638256561884852,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(-15638256561884852,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11LL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(-15638256561884852,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (1,1) .done .done)))

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(-15638256561884852,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11LRL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(-15638256561884852,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(-15638256561884852,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

theorem exactR11LRR : native3View.lookup (270,8699,0,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8699,0,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨31735007297891584,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8565269638259712,[7, 12, 9, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨11519107262019072,[5, 1, 11, 6, 4, 7, 12, 9, 0, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨9459844093956352,[4, 7, 12, 9, 2, 8, 3, 10, 1, 6]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10732720701276928,[6, 4, 7, 12, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨45645044524288,[7, 12, 9, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,8699,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(-15638256561884852,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(-15638256561884852,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨31735007297891584,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8565269638259712,[7, 12, 9, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨11519107262019072,[5, 1, 11, 6, 4, 7, 12, 9, 0, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨9459844093956352,[4, 7, 12, 9, 2, 8, 3, 10, 1, 6]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10732720701276928,[6, 4, 7, 12, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨45645044524288,[7, 12, 9, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,8699,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-15638256561884852,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨31735007297891584,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8565269638259712,[7, 12, 9, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨11519107262019072,[5, 1, 11, 6, 4, 7, 12, 9, 0, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨9459844093956352,[4, 7, 12, 9, 2, 8, 3, 10, 1, 6]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10732720701276928,[6, 4, 7, 12, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨45645044524288,[7, 12, 9, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR13RLL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

theorem exactR13RLR : native3View.lookup (270,8699,1,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8699,1,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,8699,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-15638256561884852,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨31735007297891584,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8565269638259712,[7, 12, 9, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨11519107262019072,[5, 1, 11, 6, 4, 7, 12, 9, 0, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨9459844093956352,[4, 7, 12, 9, 2, 8, 3, 10, 1, 6]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10732720701276928,[6, 4, 7, 12, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨45645044524288,[7, 12, 9, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,8699,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(-15638256561884852,-14958332363542032),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15LL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(-15638256561884852,-14958332363542032),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(-15638256561884852,-14958332363542032),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨25073166668998400,[4, 7, 12, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10648439981021696,[7, 12, 9, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨12567040204948736,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4292813829865472,[6, 4, 7, 12, 9, 2, 8, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨3730993240226816,[8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15745140112866816,[4, 7, 12, 9, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (1,0) (.branch (0,3) .done .done) .done) .done)

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨25073166668998400,[4, 7, 12, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10648439981021696,[7, 12, 9, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨12567040204948736,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4292813829865472,[6, 4, 7, 12, 9, 2, 8, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨3730993240226816,[8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15745140112866816,[4, 7, 12, 9, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,8701,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B110
