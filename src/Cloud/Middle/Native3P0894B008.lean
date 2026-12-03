import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0894B008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def boxR00LL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def boxR00RL : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 11, 4, 8, 5]⟩,(.cut 2 8 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) (.branch (2,3) .done (.branch (0,1) .done .done)) .done) .done)

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (894,2180,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def boxR01LL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def boxR01LLL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,1359848396685639),(3229080932824645,4305441243766194)]

theorem exactR01LLL : native3View.lookup (894,2180,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2180,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,1) (.branch (2,1) (.branch (1,0) .done .done) .done) .done) .done)

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) (.branch (2,3) .done (.branch (0,1) .done .done)) .done) .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (894,2180,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def boxR02L : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 3, 11, 4, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (0,1) (.branch (2,1) (.branch (0,0) (.branch (1,1) .done (.branch (0,3) .done .done)) .done) .done) .done))

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (894,2180,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def boxR03L : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def boxR03LL : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def boxR03LLL : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 3, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

theorem exactR03LLR : native3View.lookup (894,2180,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2180,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 3, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (894,2180,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,11790396253380733),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR04L : Box := [(9432317002704587,11790396253380733),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 3, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(9432317002704587,11790396253380733),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR04RL : Box := [(9432317002704587,11790396253380733),(374934600857507334,378471719733521554),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 1, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(9432317002704587,11790396253380733),(378471719733521554,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR04RRL : Box := [(9432317002704587,11790396253380733),(378471719733521554,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 11, 4, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(9432317002704587,11790396253380733),(378471719733521554,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

theorem exactR04RRR : native3View.lookup (894,2185,0,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2185,0,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 5 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (894,2185,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR05LL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR05LRL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 11, 4, 5]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR05RL : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 11, 4, 8, 5]⟩,(.cut 2 8 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR05RRL : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 3, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

theorem exactR05RRR : native3View.lookup (894,2195,0,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2195,0,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 6 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (894,2195,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR06LL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR06LLL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

theorem exactR06LLL : native3View.lookup (894,2195,1,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2195,1,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR06LRL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

theorem exactR06LRL : native3View.lookup (894,2195,2,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2195,2,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 6 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR06RL : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR06RLL : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 3, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR06RRL : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 3, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 6 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (894,2195,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR07L : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR07LL : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 3, 11, 4, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 3, 11, 4, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,0) .done .done)

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (894,2195,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR08L : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR08LL : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR08LLL : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 3, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

theorem exactR08LLR : native3View.lookup (894,2195,3,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2195,3,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 3, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (894,2195,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def boxR09L : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def boxR09LL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 4, 5]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 11, 4, 8, 5, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,3) .done (.branch (2,1) (.branch (0,0) (.branch (0,1) .done (.branch (1,3) (.branch (1,1) .done .done) .done)) .done) .done)))

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (894,2203,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def boxR10LL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def boxR10LLL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def boxR10LRL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,1359848396685639),(3229080932824645,4305441243766194)]

theorem exactR10LRL : native3View.lookup (894,2203,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2203,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def boxR10RL : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def boxR10RLL : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,1359848396685639),(3229080932824645,4305441243766194)]

theorem exactR10RLL : native3View.lookup (894,2203,1,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2203,1,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

theorem exactR10RLR : native3View.lookup (894,2203,2,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2203,2,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def boxR10RRL : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,1359848396685639),(3229080932824645,4305441243766194)]

theorem exactR10RRL : native3View.lookup (894,2203,3,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2203,3,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

theorem exactR10RRR : native3View.lookup (894,2203,4,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2203,4,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (894,2203,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def boxR11L : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 11, 4, 8, 5, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 4, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (894,2203,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def boxR12LL : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def boxR12LLL : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,1359848396685639),(3229080932824645,4305441243766194)]

theorem exactR12LLL : native3View.lookup (894,2203,5,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2203,5,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

theorem exactR12LLR : native3View.lookup (894,2203,6,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2203,6,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def boxR12LRL : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,1359848396685639),(3229080932824645,4305441243766194)]

theorem exactR12LRL : native3View.lookup (894,2203,7,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2203,7,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

theorem exactR12LRR : native3View.lookup (894,2203,8,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2203,8,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 8, 12]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (894,2203,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR13LL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 4, 5]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR13LRL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 4, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 4, 5]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 11, 4, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,3) .done .done))

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (894,2217,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR14L : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR14LL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR14LLL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 8, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR14LRL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

theorem exactR14LRL : native3View.lookup (894,2217,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2217,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 6 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR14RL : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR14RLL : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

theorem exactR14RLL : native3View.lookup (894,2217,1,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2217,1,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

theorem exactR14RLR : native3View.lookup (894,2217,2,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2217,2,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR14RRL : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 11, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (1,0) .done .done) .done))

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

theorem exactR14RRR : native3View.lookup (894,2217,3,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2217,3,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 6 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (894,2217,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR15L : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 11, 4, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 4, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (894,2217,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0894B008
