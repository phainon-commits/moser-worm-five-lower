import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0334B039
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR00L : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def boxR00LL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00RL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00RRL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 4 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (334,1315,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR01L : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR01RL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 4 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (334,1315,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(0,1359848396685639),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(0,1359848396685639),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02LL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02LLL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR02LLR : native3View.lookup (334,1315,0,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1315,0,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(0,1359848396685639),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02LRL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(0,1359848396685639),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(0,1359848396685639),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR02LRR : native3View.lookup (334,1315,1,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1315,1,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 8 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(0,1359848396685639),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RLL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR02RLR : native3View.lookup (334,1315,2,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1315,2,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(0,1359848396685639),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RRL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(0,1359848396685639),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(0,1359848396685639),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR02RRR : native3View.lookup (334,1315,3,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1315,3,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 4 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (334,1315,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LLL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03LLR : native3View.lookup (334,1315,4,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1315,4,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LRL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03LRR : native3View.lookup (334,1315,5,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1315,5,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 8 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RLL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR03RLR : native3View.lookup (334,1315,6,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1315,6,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RRL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR03RRR : native3View.lookup (334,1315,7,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1315,7,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (334,1315,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨16387045689329664,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨53966464863678464,[7, 0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨1704083484919808,[0, 8, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,0) .done .done))

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04LRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04LRR : native3View.lookup (334,1322,0,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1322,0,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨16387045689329664,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨53966464863678464,[7, 0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨1704083484919808,[0, 8, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,0) .done .done))

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RRR : native3View.lookup (334,1322,1,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1322,1,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (334,1322,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨16387045689329664,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨53966464863678464,[7, 0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨1704083484919808,[0, 8, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,0) .done .done))

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05LRR : native3View.lookup (334,1322,2,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1322,2,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨16387045689329664,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨53966464863678464,[7, 0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨1704083484919808,[0, 8, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,0) .done .done))

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RRR : native3View.lookup (334,1322,3,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1322,3,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 4 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (334,1322,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR06L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR06LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨16387045689329664,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨53966464863678464,[7, 0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨1704083484919808,[0, 8, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,0) .done .done))

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR06LRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR06LRL : native3View.lookup (334,1322,4,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1322,4,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR06RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨16387045689329664,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨53966464863678464,[7, 0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨1704083484919808,[0, 8, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,0) .done .done))

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR06RRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR06RRL : native3View.lookup (334,1322,5,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1322,5,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (334,1322,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR07L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR07LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨16387045689329664,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨53966464863678464,[7, 0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨1704083484919808,[0, 8, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,0) .done .done))

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR07LRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR07LRL : native3View.lookup (334,1322,6,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1322,6,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 8 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 4 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (334,1322,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(0,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR08RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR08RRR : native3View.lookup (334,1327,0,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1327,0,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 4 hit with left | right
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

theorem source_R08 : hybridView.lookup (334,1327,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(0,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR09LL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09LLL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR09LLR : native3View.lookup (334,1327,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1327,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 4 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR09LRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) .done (.branch (1,1) (.branch (0,3) .done .done) .done))))

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR09LRR : native3View.lookup (334,1327,2,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1327,2,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 4 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR09RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09RLL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR09RLR : native3View.lookup (334,1327,3,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1327,3,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 4 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩] (.branch (0,1) .done (.branch (2,1) .done .done))

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR09RRR : native3View.lookup (334,1327,4,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1327,4,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 4 hit with left | right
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

theorem source_R09 : hybridView.lookup (334,1327,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(0,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR10LL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR10LLL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7, 12, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR10LLR : native3View.lookup (334,1327,5,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1327,5,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 4 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR10LRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

theorem exactR10LRR : native3View.lookup (334,1327,6,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1327,6,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 4 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR10RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR10RLL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR10RLR : native3View.lookup (334,1327,7,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1327,7,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 4 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (334,1327,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,14148475504056880),(2719696793371278,4079545190056917),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR11L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(2719696793371278,4079545190056917),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(2719696793371278,4079545190056917),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨63588952520308224,[4, 7, 0, 8, 5, 1]⟩,.terminal⟩,⟨⟨8468641517619712,[0, 8, 1, 4, 7]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (334,1332,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,14148475504056880),(2719696793371278,4079545190056917),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(2719696793371278,4079545190056917),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(2719696793371278,4079545190056917),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨63588952520308224,[4, 7, 0, 8, 5, 1]⟩,.terminal⟩,⟨⟨8468641517619712,[0, 8, 1, 4, 7]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (334,1332,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,14148475504056880),(2719696793371278,4079545190056917),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR13L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(2719696793371278,4079545190056917),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(2719696793371278,4079545190056917),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨63588952520308224,[4, 7, 0, 8, 5, 1]⟩,.terminal⟩,⟨⟨8468641517619712,[0, 8, 1, 4, 7]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (334,1332,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14LL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨47535963777346560,[7, 12, 0, 9, 8, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 6 true (.side 12 true) (.cut 1 3 true (.side 0 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal)) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1343702277165056,[7, 12, 0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15122399196031488,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨690015291447040,[9, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1809882117253632,[7, 0, 9, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5555631378684160,[7, 0, 8, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR14LRL : native3View.lookup (334,1385,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1385,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨47535963777346560,[7, 12, 0, 9, 8, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 6 true (.side 12 true) (.cut 1 3 true (.side 0 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal)) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1343702277165056,[7, 12, 0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15122399196031488,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨690015291447040,[9, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1809882117253632,[7, 0, 9, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5555631378684160,[7, 0, 8, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 2 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨47535963777346560,[7, 12, 0, 9, 8, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 6 true (.side 12 true) (.cut 1 3 true (.side 0 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal)) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1343702277165056,[7, 12, 0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15122399196031488,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨690015291447040,[9, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1809882117253632,[7, 0, 9, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5555631378684160,[7, 0, 8, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (334,1385,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15LL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨47535963777346560,[7, 12, 0, 9, 8, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 6 true (.side 12 true) (.cut 1 3 true (.side 0 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal)) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1343702277165056,[7, 12, 0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15122399196031488,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨690015291447040,[9, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1809882117253632,[7, 0, 9, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5555631378684160,[7, 0, 8, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR15LRL : native3View.lookup (334,1385,1,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1385,1,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨47535963777346560,[7, 12, 0, 9, 8, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 6 true (.side 12 true) (.cut 1 3 true (.side 0 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal)) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1343702277165056,[7, 12, 0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15122399196031488,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨690015291447040,[9, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1809882117253632,[7, 0, 9, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5555631378684160,[7, 0, 8, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨47535963777346560,[7, 12, 0, 9, 8, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 6 true (.side 12 true) (.cut 1 3 true (.side 0 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal)) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1343702277165056,[7, 12, 0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15122399196031488,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨690015291447040,[9, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1809882117253632,[7, 0, 9, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5555631378684160,[7, 0, 8, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (334,1385,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0334B039
