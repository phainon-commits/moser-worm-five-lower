import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B046
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR00L : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR00LL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR00LLL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

theorem exactR00LLL : native3View.lookup (270,7892,12,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7892,12,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-1359848396685640,0),(4305441243766194,6458161865649291)]

theorem exactR00LLR : native3View.lookup (270,7892,13,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7892,13,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,7892,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(0,7074237752028440),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

theorem exactR01LRR : native3View.lookup (270,7893,0,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7893,0,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,7893,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02L : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02LL : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR02LLL : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 7, 0]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR02LLR : native3View.lookup (270,7893,1,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7893,1,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR02LRL : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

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

def boxR02R : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02RL : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR02RLL : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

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

theorem source_R02 : hybridView.lookup (270,7893,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03LL : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,1179039625338073),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,7893,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(0,3537118876014220),(-11898673470999344,-11558711371827934),(8072702332061613,8610882487532388),(-12918559768513574,-12238635570170754),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(0,3537118876014220),(-11898673470999344,-11558711371827934),(8072702332061613,8610882487532388),(-12918559768513574,-12238635570170754),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(0,3537118876014220),(-11898673470999344,-11558711371827934),(8072702332061613,8610882487532388),(-12918559768513574,-12238635570170754),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(0,3537118876014220),(-11898673470999344,-11558711371827934),(8072702332061613,8610882487532388),(-12918559768513574,-12238635570170754),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(0,3537118876014220),(-11898673470999344,-11558711371827934),(8072702332061613,8610882487532388),(-12918559768513574,-12238635570170754),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def boxR04RRL : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(0,1768559438007110),(-11898673470999344,-11558711371827934),(8072702332061613,8610882487532388),(-12918559768513574,-12238635570170754),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 4, 7, 9]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(1768559438007110,3537118876014220),(-11898673470999344,-11558711371827934),(8072702332061613,8610882487532388),(-12918559768513574,-12238635570170754),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 4, 7, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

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

theorem source_R04 : hybridView.lookup (270,7897,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(0,7074237752028440),(-11558711371827934,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(0,3537118876014220),(-11558711371827934,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05LL : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(0,3537118876014220),(-11558711371827934,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(0,3537118876014220),(-11558711371827934,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05LRL : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(0,3537118876014220),(-11558711371827934,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(0,3537118876014220),(-11558711371827934,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

theorem exactR05LRR : native3View.lookup (270,7899,0,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7899,0,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,7899,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LL : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR06LLL : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR06LLL : native3View.lookup (270,7899,1,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7899,1,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LRL : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR06LRL : native3View.lookup (270,7899,2,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7899,2,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done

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

def boxR06R : Box := [(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,7899,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(0,7074237752028440),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,7900,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08LL : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9149062643003162),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR08LLL : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9149062643003162),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR08LLL : native3View.lookup (270,7900,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7900,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9149062643003162),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 8 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9149062643003162),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,7900,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(0,7074237752028440),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12918559768513574,-12238635570170754),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12918559768513574,-12238635570170754),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09LL : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12918559768513574,-12238635570170754),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 10, 1, 4, 7, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12918559768513574,-12238635570170754),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09LRL : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12918559768513574,-12238635570170754),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12918559768513574,-12238635570170754),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

theorem exactR09LRR : native3View.lookup (270,7902,0,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7902,0,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 8 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12918559768513574,-12238635570170754),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,7902,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12918559768513574,-12238635570170754),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12918559768513574,-12238635570170754),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10LL : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12918559768513574,-12238635570170754),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR10LLL : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12918559768513574,-12238635570170754),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR10LLL : native3View.lookup (270,7902,1,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7902,1,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12918559768513574,-12238635570170754),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 11, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12918559768513574,-12238635570170754),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10LRL : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12918559768513574,-12238635570170754),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR10LRL : native3View.lookup (270,7902,2,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7902,2,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12918559768513574,-12238635570170754),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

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

def boxR10R : Box := [(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12918559768513574,-12238635570170754),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,7902,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11L : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RLL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11RLR : native3View.lookup (270,7904,0,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7904,0,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 7 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR11RRL : native3View.lookup (270,7904,1,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7904,1,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (270,7904,2,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7904,2,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 7 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,7904,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12L : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12LL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12LLL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR12LLL : native3View.lookup (270,7904,3,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7904,3,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 7 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12LRL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR12LRL : native3View.lookup (270,7904,4,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7904,4,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR12LRR : native3View.lookup (270,7904,5,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7904,5,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 7 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RLL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR12RLL : native3View.lookup (270,7904,6,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7904,6,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12RLR : native3View.lookup (270,7904,7,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7904,7,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 7 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR12RRL : native3View.lookup (270,7904,8,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7904,8,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12RRR : native3View.lookup (270,7904,9,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7904,9,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,7904,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR13L : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13RLL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR13RLL : native3View.lookup (270,7904,10,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7904,10,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR13RLR : native3View.lookup (270,7904,11,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7904,11,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 7 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,7904,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR14L : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR14LL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR14LLL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR14LLR : native3View.lookup (270,7904,12,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7904,12,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 7 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR14LRL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

theorem exactR14LRL : native3View.lookup (270,7904,13,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7904,13,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR14LRR : native3View.lookup (270,7904,14,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7904,14,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 7 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4, 7, 12, 9]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,7904,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR15L : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR15LL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR15LLL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

theorem exactR15LLL : native3View.lookup (270,7904,15,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7904,15,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-1359848396685640,0),(4305441243766194,6458161865649291)]

theorem exactR15LLR : native3View.lookup (270,7904,16,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7904,16,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 7 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR15LRL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

theorem exactR15LRL : native3View.lookup (270,7904,17,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7904,17,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-1359848396685640,0),(4305441243766194,6458161865649291)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 7 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4, 7, 12, 9]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,7904,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B046
