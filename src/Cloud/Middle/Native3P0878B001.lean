import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0878B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(4716158501352293,9432317002704587),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00LL : Box := [(4716158501352293,9432317002704587),(339563412097365133,353711887601422013),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 3, 1, 8, 4, 5, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (1,3) .done (.branch (0,1) .done .done))

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR00LRL : native3View.lookup (878,418,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,418,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 3, 1, 8, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,9432317002704587),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (878,418,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 7, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(4716158501352293,9432317002704587),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(4716158501352293,9432317002704587),(339563412097365133,353711887601422013),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 8, 4, 5, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR01RRL : native3View.lookup (878,418,1,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,418,1,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 8, 4, 12]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done .done) .done)

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (878,418,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(10878787173485113,21757574346970226),(0,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(4716158501352293,9432317002704587),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 8, 4, 5, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal (.cut 3 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (878,418,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(10878787173485113,21757574346970226),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(4716158501352293,9432317002704587),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 8, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (878,418,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(367860363105478894,396157314113592655),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(4716158501352293,9432317002704587),(367860363105478894,396157314113592655),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR04LL : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR04LLL : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR04LLL : native3View.lookup (878,418,2,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,418,2,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 3, 1, 8, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(4716158501352293,9432317002704587),(367860363105478894,396157314113592655),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR04RLL : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR04RLL : native3View.lookup (878,418,3,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,418,3,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR04RLR : native3View.lookup (878,418,4,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,418,4,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR04RRL : native3View.lookup (878,418,5,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,418,5,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR04RRR : native3View.lookup (878,418,6,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,418,6,0),boxR04RRR,exactR04RRR,hit⟩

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

theorem source_R04 : hybridView.lookup (878,418,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(367860363105478894,396157314113592655),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(367860363105478894,396157314113592655),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(4716158501352293,9432317002704587),(367860363105478894,396157314113592655),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR05RLR : native3View.lookup (878,418,7,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,418,7,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (878,418,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(367860363105478894,396157314113592655),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(10878787173485113,21757574346970226),(0,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(367860363105478894,396157314113592655),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 3, 1, 8, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,9432317002704587),(367860363105478894,396157314113592655),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 8, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (878,418,6,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,14148475504056880),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(0,2719696793371278),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(9432317002704587,14148475504056880),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(0,2719696793371278),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(9432317002704587,14148475504056880),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(0,2719696793371278),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 8, 4, 5, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal (.cut 3 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (878,468,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,14148475504056880),(367860363105478894,396157314113592655),(14148475504056880,21222713256085320),(0,2719696793371278),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(9432317002704587,14148475504056880),(367860363105478894,396157314113592655),(14148475504056880,21222713256085320),(0,2719696793371278),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(9432317002704587,14148475504056880),(367860363105478894,396157314113592655),(14148475504056880,21222713256085320),(0,2719696793371278),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 4, 12]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (878,468,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR09L : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(0,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 8, 4, 5, 0, 2]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR09RL : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (2,0) .done (.branch (2,3) (.branch (0,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done) (.branch (1,0) .done (.branch (0,0) .done .done))))) .done))

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR09RRL : Box := [(0,9432317002704587),(367860363105478894,374934600857507334),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 8, 4, 5, 0, 2]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR09RRR : native3View.lookup (878,618,0,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,618,0,0),boxR09RRR,exactR09RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (878,618,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR10L : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(0,4305441243766194),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 8, 4, 5, 0, 2]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR10RL : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR10RLL : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,21222713256085320),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(21222713256085320,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 8, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR10RRL : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,21222713256085320),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(21222713256085320,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (878,618,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR11L : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(0,4305441243766194),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 8, 4, 5, 0, 2]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR11RL : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR11RLL : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,21222713256085320),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (2,1) .done (.branch (2,3) (.branch (1,0) .done (.branch (0,3) .done .done)) .done))) .done))

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(21222713256085320,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (2,0) .done (.branch (1,0) .done (.branch (0,0) .done .done)))) .done))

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
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (878,618,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(0,7074237752028440),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨26720833505716736,[4, 0, 2, 6, 3, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15467710831950848,[0, 6, 1, 8, 4]⟩,.terminal⟩,⟨⟨24025955318359040,[8, 5, 0, 6, 3, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5843094381901312,[0, 6, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RL : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RLL : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨26720833505716736,[4, 0, 2, 6, 3, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15467710831950848,[0, 6, 1, 8, 4]⟩,.terminal⟩,⟨⟨24025955318359040,[8, 5, 0, 6, 3, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5843094381901312,[0, 6, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(0,7074237752028440),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 4 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨26720833505716736,[4, 0, 2, 6, 3, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15467710831950848,[0, 6, 1, 8, 4]⟩,.terminal⟩,⟨⟨24025955318359040,[8, 5, 0, 6, 3, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5843094381901312,[0, 6, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (878,650,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨26720833505716736,[4, 0, 2, 6, 3, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15467710831950848,[0, 6, 1, 8, 4]⟩,.terminal⟩,⟨⟨24025955318359040,[8, 5, 0, 6, 3, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5843094381901312,[0, 6, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RLL : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨26720833505716736,[4, 0, 2, 6, 3, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15467710831950848,[0, 6, 1, 8, 4]⟩,.terminal⟩,⟨⟨24025955318359040,[8, 5, 0, 6, 3, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5843094381901312,[0, 6, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR13RLR : native3View.lookup (878,650,0,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,650,0,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 4 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨26720833505716736,[4, 0, 2, 6, 3, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15467710831950848,[0, 6, 1, 8, 4]⟩,.terminal⟩,⟨⟨24025955318359040,[8, 5, 0, 6, 3, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5843094381901312,[0, 6, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (878,650,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR14L : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR14LL : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR14LLL : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(0,7074237752028440),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR14LLL : native3View.lookup (878,772,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,772,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR14LLR : native3View.lookup (878,772,1,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,772,1,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR14LRL : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(0,7074237752028440),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR14LRR : native3View.lookup (878,772,2,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,772,2,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 2 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR14RL : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR14RLL : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(0,7074237752028440),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR14RLL : native3View.lookup (878,772,3,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,772,3,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR14RLR : native3View.lookup (878,772,4,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,772,4,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR14RRL : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(0,7074237752028440),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR14RRL : native3View.lookup (878,772,5,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,772,5,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR14RRR : native3View.lookup (878,772,6,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,772,6,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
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

theorem source_R14 : hybridView.lookup (878,772,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR15L : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 8, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR15RL : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR15RLL : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(0,7074237752028440),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR15RLL : native3View.lookup (878,772,7,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,772,7,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR15RLR : native3View.lookup (878,772,8,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,772,8,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 3, 8, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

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
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (878,772,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0878B001
