import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0334B043
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR00L : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00LL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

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

def boxR00R : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00RRL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR00RRR : native3View.lookup (334,1594,0,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1594,0,0),boxR00RRR,exactR00RRR,hit⟩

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

theorem source_R00 : hybridView.lookup (334,1594,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR01L : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01LL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01LLL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR01LLL : native3View.lookup (334,1594,1,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1594,1,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR01RLL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01RLL : native3View.lookup (334,1594,2,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1594,2,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01RRL : native3View.lookup (334,1594,3,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1594,3,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01RRR : native3View.lookup (334,1594,4,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1594,4,0),boxR01RRR,exactR01RRR,hit⟩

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

theorem source_R01 : hybridView.lookup (334,1594,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02LRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR02LRR : native3View.lookup (334,1595,0,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1595,0,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02RRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR02RRR : native3View.lookup (334,1595,1,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1595,1,0),boxR02RRR,exactR02RRR,hit⟩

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

theorem source_R02 : hybridView.lookup (334,1595,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03LLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR03LLL : native3View.lookup (334,1595,2,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1595,2,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR03LLR : native3View.lookup (334,1595,3,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1595,3,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03LRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03LRL : native3View.lookup (334,1595,4,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1595,4,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03LRR : native3View.lookup (334,1595,5,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1595,5,0),boxR03LRR,exactR03LRR,hit⟩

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

def boxR03R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR03RLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR03RLL : native3View.lookup (334,1595,6,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1595,6,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR03RLR : native3View.lookup (334,1595,7,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1595,7,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR03RRL : native3View.lookup (334,1595,8,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1595,8,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR03RRR : native3View.lookup (334,1595,9,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1595,9,0),boxR03RRR,exactR03RRR,hit⟩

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

theorem source_R03 : hybridView.lookup (334,1595,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(125567720098504814,127336279536511924),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(0,9432317002704587),(125567720098504814,127336279536511924),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04LL : Box := [(0,9432317002704587),(125567720098504814,127336279536511924),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,9432317002704587),(125567720098504814,127336279536511924),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04LRL : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04LRL : native3View.lookup (334,1598,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1598,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(4716158501352293,9432317002704587),(125567720098504814,127336279536511924),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 0 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,9432317002704587),(125567720098504814,127336279536511924),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RL : Box := [(0,9432317002704587),(125567720098504814,127336279536511924),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,9432317002704587),(125567720098504814,127336279536511924),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RRL : native3View.lookup (334,1598,1,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1598,1,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(4716158501352293,9432317002704587),(125567720098504814,127336279536511924),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RRR : native3View.lookup (334,1598,2,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1598,2,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 0 hit with left | right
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

theorem source_R04 : hybridView.lookup (334,1598,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(0,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LL : Box := [(0,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05LLL : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR05LLL : native3View.lookup (334,1598,3,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1598,3,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(4716158501352293,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR05LLR : native3View.lookup (334,1598,4,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1598,4,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 0 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05LRL : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05LRL : native3View.lookup (334,1598,5,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1598,5,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(4716158501352293,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 0 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RL : Box := [(0,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR05RLL : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR05RLL : native3View.lookup (334,1598,6,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1598,6,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(4716158501352293,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR05RLR : native3View.lookup (334,1598,7,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1598,7,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 0 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RRL : native3View.lookup (334,1598,8,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1598,8,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(4716158501352293,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RRR : native3View.lookup (334,1598,9,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1598,9,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 0 hit with left | right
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

theorem source_R05 : hybridView.lookup (334,1598,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RL : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR06RRL : native3View.lookup (334,1608,0,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1608,0,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨13245812070779392,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨19604851398188800,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨39206930568959744,[4, 7, 0, 8, 2, 1]⟩,.terminal⟩] (.branch (0,0) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 0 hit with left | right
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

theorem source_R06 : hybridView.lookup (334,1608,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,1) .done .done) .done)

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RL : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR07RRL : native3View.lookup (334,1608,1,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1608,1,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨13245812070779392,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨19604851398188800,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨39206930568959744,[4, 7, 0, 8, 2, 1]⟩,.terminal⟩] (.branch (0,0) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 0 hit with left | right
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

theorem source_R07 : hybridView.lookup (334,1608,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6119317785085375),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(5439393586742556,6119317785085375),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR08RLL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR08RLR : native3View.lookup (334,1614,0,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1614,0,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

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

theorem source_R08 : hybridView.lookup (334,1614,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(5439393586742556,6119317785085375),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09LL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(5439393586742556,6119317785085375),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR09LLL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(5439393586742556,6119317785085375),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR09LLL : native3View.lookup (334,1614,1,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1614,1,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(5439393586742556,6119317785085375),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR09LLR : native3View.lookup (334,1614,2,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1614,2,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 8 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(5439393586742556,6119317785085375),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR09LRL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(5439393586742556,6119317785085375),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(5439393586742556,6119317785085375),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR09LRR : native3View.lookup (334,1614,3,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1614,3,0),boxR09LRR,exactR09LRR,hit⟩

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

def boxR09R : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(5439393586742556,6119317785085375),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(5439393586742556,6119317785085375),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(5439393586742556,6119317785085375),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(5439393586742556,6119317785085375),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR09RLR : native3View.lookup (334,1614,4,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1614,4,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(5439393586742556,6119317785085375),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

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

theorem source_R09 : hybridView.lookup (334,1614,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10LRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12, 9]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR10LRR : native3View.lookup (334,1617,0,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1617,0,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 2 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR10RRR : native3View.lookup (334,1617,1,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1617,1,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 2 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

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

theorem source_R10 : hybridView.lookup (334,1617,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR11L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR11RRL : native3View.lookup (334,1617,2,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1617,2,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (334,1617,3,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1617,3,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 2 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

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

theorem source_R11 : hybridView.lookup (334,1617,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12L : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12LL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12LRL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨5325382556904704,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨46622040139669504,[7, 0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨20110171341353728,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 0 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12RL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨5325382556904704,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨46622040139669504,[7, 0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨20110171341353728,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 0 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (334,1647,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR13L : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR13LL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7]⟩,(.rotate 3 .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (0,3) .done (.branch (1,1) .done .done))))

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13LRL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR13LRL : native3View.lookup (334,1647,0,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1647,0,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨5325382556904704,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨46622040139669504,[7, 0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨20110171341353728,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 0 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨5325382556904704,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨46622040139669504,[7, 0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨20110171341353728,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR13RRR : native3View.lookup (334,1647,1,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1647,1,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 0 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (334,1647,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14L : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14LLL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨5325382556904704,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨46622040139669504,[7, 0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨20110171341353728,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 0 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14LRL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨5325382556904704,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨46622040139669504,[7, 0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨20110171341353728,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 0 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14RL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RLL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨5325382556904704,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨46622040139669504,[7, 0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨20110171341353728,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 0 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨5325382556904704,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨46622040139669504,[7, 0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨20110171341353728,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 0 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (334,1647,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR15L : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR15LL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR15LLL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR15LLL : native3View.lookup (334,1647,2,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1647,2,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨5325382556904704,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨46622040139669504,[7, 0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨20110171341353728,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 0 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15LRL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR15LRL : native3View.lookup (334,1647,3,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1647,3,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨5325382556904704,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨46622040139669504,[7, 0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨20110171341353728,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 0 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def boxR15RLL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨5325382556904704,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨46622040139669504,[7, 0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨20110171341353728,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 0 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨5325382556904704,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨46622040139669504,[7, 0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨20110171341353728,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(-679924198342820,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR15RRR : native3View.lookup (334,1647,4,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1647,4,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 0 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (334,1647,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0334B043
