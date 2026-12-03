import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B160
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00L : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00LLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨17063546307478784,[7, 0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨54410890925875712,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨583156804573440,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR00LLR : native3View.lookup (270,10462,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10462,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 1 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨17063546307478784,[7, 0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨54410890925875712,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨583156804573440,[0, 2, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 0 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨17063546307478784,[7, 0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨54410890925875712,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨583156804573440,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00RLR : native3View.lookup (270,10462,1,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10462,1,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 1 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨17063546307478784,[7, 0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨54410890925875712,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨583156804573440,[0, 2, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 0 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,10462,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR01L : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR01LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR01LLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨17063546307478784,[7, 0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨54410890925875712,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨583156804573440,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01LLR : native3View.lookup (270,10462,2,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10462,2,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 1 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨17063546307478784,[7, 0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨54410890925875712,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨583156804573440,[0, 2, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 0 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨17063546307478784,[7, 0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨54410890925875712,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨583156804573440,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01RLR : native3View.lookup (270,10462,3,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10462,3,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨17063546307478784,[7, 0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨54410890925875712,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨583156804573440,[0, 2, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,10462,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02L : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02LLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨17063546307478784,[7, 0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨54410890925875712,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨583156804573440,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR02LLR : native3View.lookup (270,10462,4,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10462,4,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨17063546307478784,[7, 0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨54410890925875712,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨583156804573440,[0, 2, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 0 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨17063546307478784,[7, 0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨54410890925875712,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨583156804573440,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR02RLR : native3View.lookup (270,10462,5,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10462,5,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 1 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨17063546307478784,[7, 0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨54410890925875712,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨583156804573440,[0, 2, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 0 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,10462,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR03L : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR03LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 11, 4, 7]⟩,(.rotate 8 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,3) (.branch (1,0) .done .done) .done) .done))

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨17063546307478784,[7, 0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨54410890925875712,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨583156804573440,[0, 2, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 0 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨17063546307478784,[7, 0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨54410890925875712,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨583156804573440,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR03RLR : native3View.lookup (270,10462,6,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10462,6,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨17063546307478784,[7, 0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨54410890925875712,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨583156804573440,[0, 2, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 0 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,10462,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR04LL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-2719696793371279,0),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨16715275518619392,[7, 12, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27019967743517952,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8336378964617472,[7, 0, 2, 5, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7818955098010880,[5, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10773630627505920,[3, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨252939927738112,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1140446157918208,[1, 4, 7, 12, 0, 9, 8, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 10, 1, 4, 7, 12]⟩,(.cut 3 6 true (.side 10 true) .terminal (.cut 2 6 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (0,1) .done (.branch (2,0) .done .done)) .done)))

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-2719696793371279,0),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨16715275518619392,[7, 12, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27019967743517952,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8336378964617472,[7, 0, 2, 5, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7818955098010880,[5, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10773630627505920,[3, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨252939927738112,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1140446157918208,[1, 4, 7, 12, 0, 9, 8, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done (.branch (0,3) .done .done)) .done)))

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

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

theorem source_R04 : hybridView.lookup (270,10464,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05LL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨16715275518619392,[7, 12, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27019967743517952,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8336378964617472,[7, 0, 2, 5, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7818955098010880,[5, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10773630627505920,[3, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨252939927738112,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1140446157918208,[1, 4, 7, 12, 0, 9, 8, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨16715275518619392,[7, 12, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27019967743517952,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8336378964617472,[7, 0, 2, 5, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7818955098010880,[5, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10773630627505920,[3, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨252939927738112,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1140446157918208,[1, 4, 7, 12, 0, 9, 8, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨16715275518619392,[7, 12, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27019967743517952,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8336378964617472,[7, 0, 2, 5, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7818955098010880,[5, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10773630627505920,[3, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨252939927738112,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1140446157918208,[1, 4, 7, 12, 0, 9, 8, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,0) .done (.branch (2,3) .done (.branch (1,0) .done .done))) .done))

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨16715275518619392,[7, 12, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27019967743517952,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8336378964617472,[7, 0, 2, 5, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7818955098010880,[5, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10773630627505920,[3, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨252939927738112,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1140446157918208,[1, 4, 7, 12, 0, 9, 8, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,10464,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR06L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR06LL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨28701159599026944,[7, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15654533240380672,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15480687122863616,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6812377453063424,[8, 5, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5408836622593280,[8, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR06LRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨28701159599026944,[7, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15654533240380672,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15480687122863616,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6812377453063424,[8, 5, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5408836622593280,[8, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR06LRR : native3View.lookup (270,10465,0,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10465,0,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨28701159599026944,[7, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15654533240380672,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15480687122863616,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6812377453063424,[8, 5, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5408836622593280,[8, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,10465,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07LL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨28701159599026944,[7, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15654533240380672,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15480687122863616,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6812377453063424,[8, 5, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5408836622593280,[8, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07LRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨28701159599026944,[7, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15654533240380672,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15480687122863616,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6812377453063424,[8, 5, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5408836622593280,[8, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR07LRR : native3View.lookup (270,10465,1,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10465,1,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 5 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨28701159599026944,[7, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15654533240380672,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15480687122863616,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6812377453063424,[8, 5, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5408836622593280,[8, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,10465,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨39883097912472576,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14516177110187264,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14287546888122880,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1756418260625152,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1614353866520064,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨39883097912472576,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14516177110187264,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14287546888122880,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1756418260625152,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1614353866520064,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR08RLR : native3View.lookup (270,10474,0,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10474,0,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 1 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨39883097912472576,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14516177110187264,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14287546888122880,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1756418260625152,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1614353866520064,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR08RRR : native3View.lookup (270,10474,1,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10474,1,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,10474,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨39883097912472576,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14516177110187264,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14287546888122880,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1756418260625152,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1614353866520064,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨39883097912472576,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14516177110187264,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14287546888122880,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1756418260625152,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1614353866520064,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR09RLR : native3View.lookup (270,10474,2,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10474,2,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 1 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨39883097912472576,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14516177110187264,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14287546888122880,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1756418260625152,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1614353866520064,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR09RRR : native3View.lookup (270,10474,3,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10474,3,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 1 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,10474,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR10L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨39883097912472576,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14516177110187264,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14287546888122880,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1756418260625152,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1614353866520064,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR10RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨39883097912472576,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14516177110187264,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14287546888122880,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1756418260625152,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1614353866520064,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR10RLR : native3View.lookup (270,10474,4,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10474,4,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 1 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨39883097912472576,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14516177110187264,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14287546888122880,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1756418260625152,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1614353866520064,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR10RRR : native3View.lookup (270,10474,5,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10474,5,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 1 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,10474,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR11L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨39883097912472576,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14516177110187264,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14287546888122880,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1756418260625152,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1614353866520064,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR11RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨39883097912472576,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14516177110187264,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14287546888122880,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1756418260625152,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1614353866520064,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR11RLR : native3View.lookup (270,10474,6,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10474,6,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 1 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨39883097912472576,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14516177110187264,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14287546888122880,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1756418260625152,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1614353866520064,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (270,10474,7,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10474,7,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 1 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,10474,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨39883097912472576,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14516177110187264,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14287546888122880,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1756418260625152,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1614353866520064,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨39883097912472576,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14516177110187264,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14287546888122880,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1756418260625152,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1614353866520064,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR12RLR : native3View.lookup (270,10474,8,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10474,8,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 1 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨39883097912472576,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14516177110187264,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14287546888122880,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1756418260625152,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1614353866520064,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12RRR : native3View.lookup (270,10474,9,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10474,9,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 1 hit with left | right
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

theorem source_R12 : hybridView.lookup (270,10474,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨39883097912472576,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14516177110187264,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14287546888122880,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1756418260625152,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1614353866520064,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR13RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨39883097912472576,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14516177110187264,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14287546888122880,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1756418260625152,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1614353866520064,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR13RLR : native3View.lookup (270,10474,10,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10474,10,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 1 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨39883097912472576,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14516177110187264,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14287546888122880,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1756418260625152,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1614353866520064,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13RRR : native3View.lookup (270,10474,11,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10474,11,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 1 hit with left | right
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

theorem source_R13 : hybridView.lookup (270,10474,5,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR14L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨39883097912472576,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14516177110187264,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14287546888122880,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1756418260625152,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1614353866520064,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨39883097912472576,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14516177110187264,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14287546888122880,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1756418260625152,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1614353866520064,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR14RLR : native3View.lookup (270,10474,12,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10474,12,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 1 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨39883097912472576,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14516177110187264,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14287546888122880,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1756418260625152,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1614353866520064,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR14RRR : native3View.lookup (270,10474,13,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10474,13,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 1 hit with left | right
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

theorem source_R14 : hybridView.lookup (270,10474,6,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR15L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨39883097912472576,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14516177110187264,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14287546888122880,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1756418260625152,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1614353866520064,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR15RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨39883097912472576,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14516177110187264,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14287546888122880,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1756418260625152,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1614353866520064,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR15RLR : native3View.lookup (270,10474,14,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10474,14,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 1 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨39883097912472576,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14516177110187264,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14287546888122880,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1756418260625152,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1614353866520064,[5, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR15RRR : native3View.lookup (270,10474,15,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10474,15,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 1 hit with left | right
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

theorem source_R15 : hybridView.lookup (270,10474,7,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B160
