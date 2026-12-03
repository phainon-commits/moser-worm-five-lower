import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B144
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00L : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00LL : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR00LLL : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR00LLL : native3View.lookup (270,9836,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9836,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR00LLR : native3View.lookup (270,9836,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9836,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR00LRL : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨11735107949380608,[6, 4, 12, 0, 9, 2, 5, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨25115124480101632,[6, 4, 7, 0, 9, 2, 8, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26088895927826688,[4, 0, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4243517109452032,[6, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨4874948571166976,[2, 1, 11, 6, 4, 12, 0]⟩,.terminal⟩] (.branch (0,3) (.branch (1,0) (.branch (0,0) .done (.branch (0,1) .done (.branch (2,3) .done .done))) .done) .done)

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR00LRR : native3View.lookup (270,9836,2,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9836,2,0),boxR00LRR,exactR00LRR,hit⟩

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

def boxR00R : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00RL : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR00RLL : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨11735107949380608,[6, 4, 12, 0, 9, 2, 5, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨25115124480101632,[6, 4, 7, 0, 9, 2, 8, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26088895927826688,[4, 0, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4243517109452032,[6, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨4874948571166976,[2, 1, 11, 6, 4, 12, 0]⟩,.terminal⟩] (.branch (0,3) (.branch (1,0) (.branch (0,0) .done (.branch (0,1) .done .done)) .done) .done)

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR00RLR : native3View.lookup (270,9836,3,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9836,3,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨11735107949380608,[6, 4, 12, 0, 9, 2, 5, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨25115124480101632,[6, 4, 7, 0, 9, 2, 8, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26088895927826688,[4, 0, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4243517109452032,[6, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨4874948571166976,[2, 1, 11, 6, 4, 12, 0]⟩,.terminal⟩] (.branch (0,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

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

theorem source_R00 : hybridView.lookup (270,9836,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR01LLL : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 6, 4, 12, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR01LLR : native3View.lookup (270,9836,4,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9836,4,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01LRR : native3View.lookup (270,9836,5,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9836,5,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 6 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR01RLL : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR01RLR : native3View.lookup (270,9836,6,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9836,6,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨11735107949380608,[6, 4, 12, 0, 9, 2, 5, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨25115124480101632,[6, 4, 7, 0, 9, 2, 8, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26088895927826688,[4, 0, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4243517109452032,[6, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨4874948571166976,[2, 1, 11, 6, 4, 12, 0]⟩,.terminal⟩] (.branch (0,3) (.branch (1,0) (.branch (0,0) .done (.branch (0,1) .done .done)) .done) .done)

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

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

theorem source_R01 : hybridView.lookup (270,9836,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR02LLL : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR02LLL : native3View.lookup (270,9836,7,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9836,7,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(11839963420357033,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02LRL : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR02LRL : native3View.lookup (270,9836,8,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9836,8,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(11839963420357033,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR02RLL : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR02RLL : native3View.lookup (270,9836,9,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9836,9,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(11839963420357033,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RRL : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR02RRL : native3View.lookup (270,9836,10,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9836,10,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(11839963420357033,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,9836,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03L : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12, 9]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) (.branch (2,1) .done (.branch (2,0) .done (.branch (0,3) (.branch (0,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done))) .done))

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03RRR : native3View.lookup (270,9837,0,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9837,0,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 7 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,9837,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR04L : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done (.branch (0,3) .done .done)) .done))

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR04RRL : native3View.lookup (270,9837,1,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9837,1,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR04RRR : native3View.lookup (270,9837,2,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9837,2,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 7 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,9837,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05L : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR05RLL : native3View.lookup (270,9837,3,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9837,3,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05RLR : native3View.lookup (270,9837,4,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9837,4,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,9837,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR06L : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06RLL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR06RLL : native3View.lookup (270,9837,5,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9837,5,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR06RLR : native3View.lookup (270,9837,6,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9837,6,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,9837,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(0,7074237752028440),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07L : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(0,7074237752028440),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(0,7074237752028440),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(0,1179039625338073),(113187804032455044,116724922908469264),(0,7074237752028440),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨14247104492943616,[6, 4, 7, 0, 2, 1]⟩,.terminal⟩,⟨⟨57810489544984320,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(0,7074237752028440),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(0,3537118876014220),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12, 9]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07RRR : native3View.lookup (270,9839,0,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9839,0,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,9839,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(0,7074237752028440),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR08L : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(0,7074237752028440),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(0,7074237752028440),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(0,1179039625338073),(113187804032455044,116724922908469264),(0,7074237752028440),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨14247104492943616,[6, 4, 7, 0, 2, 1]⟩,.terminal⟩,⟨⟨57810489544984320,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(0,7074237752028440),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(0,3537118876014220),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR08RRL : native3View.lookup (270,9839,1,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9839,1,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR08RRR : native3View.lookup (270,9839,2,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9839,2,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,9839,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09L : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(0,1179039625338073),(113187804032455044,116724922908469264),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨14247104492943616,[6, 4, 7, 0, 2, 1]⟩,.terminal⟩,⟨⟨57810489544984320,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR09RRL : native3View.lookup (270,9839,3,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9839,3,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,9839,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR10L : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(0,1179039625338073),(113187804032455044,116724922908469264),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨14247104492943616,[6, 4, 7, 0, 2, 1]⟩,.terminal⟩,⟨⟨57810489544984320,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR10RRL : native3View.lookup (270,9839,4,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9839,4,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 2 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,9839,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(0,7074237752028440),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR11L : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(0,7074237752028440),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(0,7074237752028440),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(0,1179039625338073),(113187804032455044,116724922908469264),(0,7074237752028440),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 5, 1]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(0,7074237752028440),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(0,3537118876014220),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR11RRL : native3View.lookup (270,9842,0,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9842,0,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (270,9842,1,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9842,1,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 2 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,9842,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12L : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(0,1179039625338073),(113187804032455044,116724922908469264),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 5, 1]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12RRL : native3View.lookup (270,9842,2,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9842,2,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 2 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,9842,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR13L : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(0,1179039625338073),(113187804032455044,116724922908469264),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 5, 1]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR13RRL : native3View.lookup (270,9842,3,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9842,3,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 2 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 1 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,9842,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,1179039625338073),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-11898673470999344),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(0,1179039625338073),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-11898673470999344),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,1179039625338073),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-11898673470999344),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(0,1179039625338073),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-11898673470999344),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR14RLL : Box := [(0,1179039625338073),(123799160660497704,125567720098504814),(7074237752028440,8842797190035550),(-12238635570170754,-11898673470999344),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(0,1179039625338073),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-12238635570170754,-11898673470999344),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR14RLR : native3View.lookup (270,9846,0,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9846,0,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,1179039625338073),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-11898673470999344),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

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

theorem source_R14 : hybridView.lookup (270,9846,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,1179039625338073),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-12238635570170754,-11898673470999344),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(0,1179039625338073),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-12238635570170754,-11898673470999344),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR15LL : Box := [(0,1179039625338073),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-12238635570170754,-11898673470999344),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(0,1179039625338073),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-12238635570170754,-11898673470999344),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,1179039625338073),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-12238635570170754,-11898673470999344),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(11839963420357033,12378143575827807),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(0,1179039625338073),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-12238635570170754,-11898673470999344),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(11839963420357033,12378143575827807),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(0,1179039625338073),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-12238635570170754,-11898673470999344),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(11839963420357033,12378143575827807),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (0,1) (.branch (1,1) .done .done) .done) .done) .done)

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,9847,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B144
