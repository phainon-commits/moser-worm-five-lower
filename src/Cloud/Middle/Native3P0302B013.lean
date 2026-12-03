import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0302B013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR00L : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR00LL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR00LLL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(0,3537118876014220),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR00LLR : native3View.lookup (302,663,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,663,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00RLL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(0,3537118876014220),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR00RLL : native3View.lookup (302,663,1,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,663,1,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR00RLR : native3View.lookup (302,663,2,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,663,2,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00RRL : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(0,3537118876014220),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR00RRR : native3View.lookup (302,663,3,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,663,3,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 2 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (302,663,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR01L : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01RLL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(0,3537118876014220),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01RLR : native3View.lookup (302,663,4,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,663,4,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(0,3537118876014220),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01RRR : native3View.lookup (302,663,5,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,663,5,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (302,663,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02L : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02LL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02LLL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02LRL : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR02LRL : native3View.lookup (302,663,6,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,663,6,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR02LRR : native3View.lookup (302,663,7,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,663,7,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RLL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,0) .done .done) .done))

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (302,663,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03L : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03LL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03LLL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03LRL : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03RLL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03RLL : native3View.lookup (302,663,8,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,663,8,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03RLR : native3View.lookup (302,663,9,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,663,9,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03RRL : native3View.lookup (302,663,10,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,663,10,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03RRR : native3View.lookup (302,663,11,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,663,11,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (302,663,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR04L : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR04LL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR04LLL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04LLL : native3View.lookup (302,663,12,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,663,12,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR04LRL : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04LRL : native3View.lookup (302,663,13,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,663,13,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04LRR : native3View.lookup (302,663,14,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,663,14,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 2 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RLL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RLL : native3View.lookup (302,663,15,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,663,15,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RLR : native3View.lookup (302,663,16,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,663,16,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RRL : native3View.lookup (302,663,17,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,663,17,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RRR : native3View.lookup (302,663,18,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,663,18,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (302,663,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR05L : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] (.branch (2,1) .done (.branch (0,1) .done .done))

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RLL : native3View.lookup (302,663,19,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,663,19,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RLR : native3View.lookup (302,663,20,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,663,20,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RRL : native3View.lookup (302,663,21,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,663,21,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RRR : native3View.lookup (302,663,22,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,663,22,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 2 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (302,663,6,0) = some boxR05 := by native_decide

def boxR06 : Box := [(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR06L : Box := [(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR06LL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR06LLL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR06LLR : native3View.lookup (302,664,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 2 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06RLL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (1,0) (.branch (2,3) .done (.branch (1,3) .done .done)) .done) .done)

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR06RRR : native3View.lookup (302,664,1,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,1,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (302,664,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR07L : Box := [(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RLL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR07RLR : native3View.lookup (302,664,2,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,2,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR07RRR : native3View.lookup (302,664,3,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,3,0),boxR07RRR,exactR07RRR,hit⟩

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

theorem source_R07 : hybridView.lookup (302,664,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08L : Box := [(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08LL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08LLL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08LRL : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR08LRL : native3View.lookup (302,664,4,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,4,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR08LRR : native3View.lookup (302,664,5,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,5,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 2 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08RLL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR08RRL : native3View.lookup (302,664,6,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,6,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR08RRR : native3View.lookup (302,664,7,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,7,0),boxR08RRR,exactR08RRR,hit⟩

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

theorem source_R08 : hybridView.lookup (302,664,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09L : Box := [(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09LL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09LLL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR09LLL : native3View.lookup (302,664,8,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,8,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (2,3) (.branch (0,1) (.branch (1,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done) .done) .done))

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09LRL : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (1,1) (.branch (2,0) .done .done) .done) .done))

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR09RLL : native3View.lookup (302,664,9,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,9,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR09RLR : native3View.lookup (302,664,10,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,10,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR09RRL : native3View.lookup (302,664,11,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,11,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR09RRR : native3View.lookup (302,664,12,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,12,0),boxR09RRR,exactR09RRR,hit⟩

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

theorem source_R09 : hybridView.lookup (302,664,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR10L : Box := [(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR10LL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR10LLL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR10LLL : native3View.lookup (302,664,13,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,13,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR10LRL : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR10LRL : native3View.lookup (302,664,14,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,14,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR10LRR : native3View.lookup (302,664,15,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,15,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 2 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RLL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR10RLL : native3View.lookup (302,664,16,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,16,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR10RLR : native3View.lookup (302,664,17,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,17,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR10RRL : native3View.lookup (302,664,18,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,18,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR10RRR : native3View.lookup (302,664,19,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,19,0),boxR10RRR,exactR10RRR,hit⟩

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

theorem source_R10 : hybridView.lookup (302,664,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR11L : Box := [(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def boxR11LL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def boxR11LLL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR11LLL : native3View.lookup (302,664,20,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,20,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR11LLR : native3View.lookup (302,664,21,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,21,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def boxR11LRL : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,1) (.branch (1,1) .done .done) .done))

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 2 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RLL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR11RLL : native3View.lookup (302,664,22,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,22,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR11RLR : native3View.lookup (302,664,23,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,23,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR11RRL : native3View.lookup (302,664,24,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,24,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (302,664,25,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,664,25,0),boxR11RRR,exactR11RRR,hit⟩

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

theorem source_R11 : hybridView.lookup (302,664,6,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨35570160253722880,[11, 6, 4, 7, 12, 0, 9, 8, 5, 10, 1]⟩,(.cut 1 7 true (.side 4 true) (.cut 2 6 true (.side 12 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13666429603308288,[6, 4, 7, 12, 0, 9, 5, 10, 1, 11]⟩,(.cut 0 6 true (.side 4 true) (.cut 2 6 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨4696207215779328,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18124796965117440,[11, 6, 4, 7, 12, 0, 9, 2, 3, 10, 1]⟩,(.cut 1 7 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-1359848396685640,0),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12LRL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-1359848396685640,0),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12LRL : native3View.lookup (302,679,0,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,679,0,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨35570160253722880,[11, 6, 4, 7, 12, 0, 9, 8, 5, 10, 1]⟩,(.cut 1 7 true (.side 4 true) (.cut 2 6 true (.side 12 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13666429603308288,[6, 4, 7, 12, 0, 9, 5, 10, 1, 11]⟩,(.cut 0 6 true (.side 4 true) (.cut 2 6 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨4696207215779328,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18124796965117440,[11, 6, 4, 7, 12, 0, 9, 2, 3, 10, 1]⟩,(.cut 1 7 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 3 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨35570160253722880,[11, 6, 4, 7, 12, 0, 9, 8, 5, 10, 1]⟩,(.cut 1 7 true (.side 4 true) (.cut 2 6 true (.side 12 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13666429603308288,[6, 4, 7, 12, 0, 9, 5, 10, 1, 11]⟩,(.cut 0 6 true (.side 4 true) (.cut 2 6 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨4696207215779328,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18124796965117440,[11, 6, 4, 7, 12, 0, 9, 2, 3, 10, 1]⟩,(.cut 1 7 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (302,679,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13LL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨35570160253722880,[11, 6, 4, 7, 12, 0, 9, 8, 5, 10, 1]⟩,(.cut 1 7 true (.side 4 true) (.cut 2 6 true (.side 12 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13666429603308288,[6, 4, 7, 12, 0, 9, 5, 10, 1, 11]⟩,(.cut 0 6 true (.side 4 true) (.cut 2 6 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨4696207215779328,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18124796965117440,[11, 6, 4, 7, 12, 0, 9, 2, 3, 10, 1]⟩,(.cut 1 7 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-1359848396685640,0),(8610882487532388,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13LRL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-1359848396685640,0),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13LRL : native3View.lookup (302,679,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,679,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨35570160253722880,[11, 6, 4, 7, 12, 0, 9, 8, 5, 10, 1]⟩,(.cut 1 7 true (.side 4 true) (.cut 2 6 true (.side 12 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13666429603308288,[6, 4, 7, 12, 0, 9, 5, 10, 1, 11]⟩,(.cut 0 6 true (.side 4 true) (.cut 2 6 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨4696207215779328,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18124796965117440,[11, 6, 4, 7, 12, 0, 9, 2, 3, 10, 1]⟩,(.cut 1 7 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 5 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨35570160253722880,[11, 6, 4, 7, 12, 0, 9, 8, 5, 10, 1]⟩,(.cut 1 7 true (.side 4 true) (.cut 2 6 true (.side 12 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13666429603308288,[6, 4, 7, 12, 0, 9, 5, 10, 1, 11]⟩,(.cut 0 6 true (.side 4 true) (.cut 2 6 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨4696207215779328,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18124796965117440,[11, 6, 4, 7, 12, 0, 9, 2, 3, 10, 1]⟩,(.cut 1 7 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (302,679,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14RLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (0,1) (.branch (1,0) .done .done) .done)

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR14RLR : native3View.lookup (302,682,0,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,682,0,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 7 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR14RRL : native3View.lookup (302,682,1,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,682,1,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR14RRR : native3View.lookup (302,682,2,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,682,2,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 7 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 3 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (302,682,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (2,1) (.branch (1,1) .done .done) .done) .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (302,682,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0302B013
