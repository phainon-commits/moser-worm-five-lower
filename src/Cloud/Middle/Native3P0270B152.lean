import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B152
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8341792409797000),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8341792409797000),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR00LL : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8341792409797000),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR00LLL : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8341792409797000),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR00LLL : native3View.lookup (270,10033,2,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10033,2,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(1179039625338073,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8341792409797000),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 3, 1, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 1 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8341792409797000),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8341792409797000),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8341792409797000),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR00RLL : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8341792409797000),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR00RLL : native3View.lookup (270,10033,3,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10033,3,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(1179039625338073,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8341792409797000),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR00RLR : native3View.lookup (270,10033,4,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10033,4,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 1 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8341792409797000),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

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

theorem source_R00 : hybridView.lookup (270,10033,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01L : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR01LL : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR01LRL : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR01LRL : native3View.lookup (270,10034,0,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10034,0,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(1179039625338073,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR01LRR : native3View.lookup (270,10034,1,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10034,1,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 1 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR01RL : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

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

theorem source_R01 : hybridView.lookup (270,10034,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02L : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR02LL : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,10034,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR03LL : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR03LLL : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR03LLL : native3View.lookup (270,10034,3,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10034,3,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(1179039625338073,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 3, 1, 11, 4, 7, 12, 0]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR03RLL : Box := [(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR03RLL : native3View.lookup (270,10034,4,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10034,4,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(1179039625338073,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR03RLR : native3View.lookup (270,10034,5,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10034,5,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11558711371827934,-11218749272656524),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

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

theorem source_R03 : hybridView.lookup (270,10034,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(1768559438007109,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9687242798473936,9956332876209323),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR04L : Box := [(1768559438007109,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,8842797190035550),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9687242798473936,9956332876209323),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 10, 1, 11, 4, 7, 12, 0]⟩,(.cut 1 7 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(1768559438007109,2358079250676146),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9687242798473936,9956332876209323),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (2,3) (.branch (1,1) .done (.branch (1,3) .done (.branch (0,1) .done .done))) .done) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,10039,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(1768559438007109,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9687242798473936,9956332876209323),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR05L : Box := [(1768559438007109,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,8842797190035550),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9687242798473936,9956332876209323),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 10, 1, 11, 4, 7]⟩,(.rotate 9 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(1768559438007109,2358079250676146),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9687242798473936,9956332876209323),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,10039,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(1768559438007109,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9956332876209323,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR06L : Box := [(1768559438007109,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9956332876209323,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 2, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(1768559438007109,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9956332876209323,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR06RL : Box := [(1768559438007109,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,8842797190035550),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9956332876209323,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 11, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(1768559438007109,2358079250676146),(122030601222490594,123799160660497704),(8842797190035550,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9956332876209323,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,10041,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(1768559438007109,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9956332876209323,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR07L : Box := [(1768559438007109,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9956332876209323,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR07LL : Box := [(1768559438007109,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,8842797190035550),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9956332876209323,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 11, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(1768559438007109,2358079250676146),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9956332876209323,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(1768559438007109,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9956332876209323,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR07RL : Box := [(1768559438007109,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,8842797190035550),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9956332876209323,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 3, 10, 1, 11, 4, 7, 12, 0]⟩,(.cut 1 7 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(1768559438007109,2358079250676146),(125567720098504814,127336279536511924),(8842797190035550,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9956332876209323,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,10042,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(1768559438007109,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9956332876209323,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR08L : Box := [(1768559438007109,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9956332876209323,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR08LL : Box := [(1768559438007109,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,8842797190035550),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9956332876209323,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(1768559438007109,2358079250676146),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9956332876209323,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(1768559438007109,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9956332876209323,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR08RL : Box := [(1768559438007109,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,8842797190035550),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9956332876209323,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 10, 1, 11, 4, 7]⟩,(.rotate 9 .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(1768559438007109,2358079250676146),(125567720098504814,127336279536511924),(8842797190035550,10611356628042660),(-9518938776799475,-9178976677628066),(8341792409797000,8610882487532388),(-11218749272656524,-10878787173485114),(9956332876209323,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,10042,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR09LL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR09LRL : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR09LRL : native3View.lookup (270,10044,0,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10044,0,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR09LRR : native3View.lookup (270,10044,1,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10044,1,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 1 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR09RL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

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

theorem source_R09 : hybridView.lookup (270,10044,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR10LL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR10LRL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR10LRL : native3View.lookup (270,10044,2,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10044,2,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 0, 2, 3, 1]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 1 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR10RL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,10044,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR11LL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR11LLL : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR11LLL : native3View.lookup (270,10044,3,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10044,3,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR11LLR : native3View.lookup (270,10044,4,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10044,4,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 1 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR11RLL : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR11RLL : native3View.lookup (270,10044,5,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10044,5,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR11RLR : native3View.lookup (270,10044,6,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10044,6,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 1 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,10044,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR12LLL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR12LLL : native3View.lookup (270,10044,7,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10044,7,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 0, 2, 3, 1]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 1 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR12RLL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR12RLL : native3View.lookup (270,10044,8,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10044,8,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 0, 2, 3, 1]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 1 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,10044,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR13L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR13LL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR13LRL : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 4, 7, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 0, 2, 3, 1]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 1 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR13RL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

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

theorem source_R13 : hybridView.lookup (270,10045,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR14RLL : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 0, 2, 3, 1]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 1 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(8072702332061613,8610882487532388),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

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

theorem source_R14 : hybridView.lookup (270,10045,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(-10878787173485114,-10198862975142295),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(-10878787173485114,-10198862975142295),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(-10878787173485114,-10198862975142295),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(-10878787173485114,-10198862975142295),(8610882487532388,9687242798473936),(-12918559768513574,-12238635570170754),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15RLL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(-10878787173485114,-10198862975142295),(8610882487532388,9687242798473936),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(-10878787173485114,-10198862975142295),(8610882487532388,9687242798473936),(-12918559768513574,-12238635570170754),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR15RLR : native3View.lookup (270,10062,0,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10062,0,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(-10878787173485114,-10198862975142295),(9687242798473936,10763603109415485),(-12918559768513574,-12238635570170754),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 4 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,10062,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B152
