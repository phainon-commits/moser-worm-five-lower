import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0894B016
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def boxR00L : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 5]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) (.branch (1,0) .done (.branch (2,0) (.branch (0,3) (.branch (0,1) .done .done) .done) .done)) .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def boxR00RL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (894,4068,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def boxR01L : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def boxR01LL : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 4, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def boxR01RL : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (894,4068,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def boxR02L : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def boxR02LL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (894,4068,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def boxR03L : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done .done) .done)

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (894,4068,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04LL : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04LLL : Box := [(4716158501352293,9432317002704587),(367860363105478894,374934600857507334),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR04LLL : native3View.lookup (894,4184,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,4184,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(4716158501352293,9432317002704587),(374934600857507334,382008838609535774),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR04LLR : native3View.lookup (894,4184,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,4184,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 1 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04RLL : Box := [(4716158501352293,9432317002704587),(367860363105478894,374934600857507334),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR04RLL : native3View.lookup (894,4184,2,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,4184,2,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(4716158501352293,9432317002704587),(374934600857507334,382008838609535774),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR04RLR : native3View.lookup (894,4184,3,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,4184,3,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 1 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (894,4184,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR05LL : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR05LLL : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR05LLL : native3View.lookup (894,4184,4,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,4184,4,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(4716158501352293,9432317002704587),(389083076361564214,396157314113592655),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 1 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 3, 1, 11, 8, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR05RRL : native3View.lookup (894,4184,5,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,4184,5,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(4716158501352293,9432317002704587),(389083076361564214,396157314113592655),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 8]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 1 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (894,4184,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) .done .done))

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 7, 8, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (894,4184,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def boxR07L : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 3, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 8, 5]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (894,4194,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def boxR08L : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 3, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (894,4194,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def boxR09L : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 3, 1, 11, 4, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 4, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (894,4194,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def boxR10L : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 3, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 8]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (894,4194,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 3, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 8, 5]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (894,4278,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(17685594380071100,21222713256085320),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(17685594380071100,21222713256085320),(10878787173485113,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨19243598718630144,[5, 0, 9, 6, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15532601606082560,[5, 0, 9, 6, 3, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14178354818145024,[0, 9, 6, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12364717512979200,[0, 9, 3, 8, 4]⟩,.terminal⟩,⟨⟨10738321382091008,[0, 9, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨19243598718630144,[5, 0, 9, 6, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15532601606082560,[5, 0, 9, 6, 3, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14178354818145024,[0, 9, 6, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12364717512979200,[0, 9, 3, 8, 4]⟩,.terminal⟩,⟨⟨10738321382091008,[0, 9, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨19243598718630144,[5, 0, 9, 6, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15532601606082560,[5, 0, 9, 6, 3, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14178354818145024,[0, 9, 6, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12364717512979200,[0, 9, 3, 8, 4]⟩,.terminal⟩,⟨⟨10738321382091008,[0, 9, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 7, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 6 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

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

theorem source_R12 : hybridView.lookup (894,4463,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨45592037286235392,[11, 8, 5, 0, 9, 6, 1]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨26024262018440960,[0, 9, 6, 3, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨441294733251584,[0, 9, 6, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(4716158501352293,9432317002704587),(389083076361564214,396157314113592655),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(4716158501352293,9432317002704587),(389083076361564214,396157314113592655),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(12916323731298582,17221764975064777),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨45592037286235392,[11, 8, 5, 0, 9, 6, 1]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨26024262018440960,[0, 9, 6, 3, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨441294733251584,[0, 9, 6, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(4716158501352293,9432317002704587),(389083076361564214,396157314113592655),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(12916323731298582,17221764975064777),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(4716158501352293,9432317002704587),(389083076361564214,396157314113592655),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨45592037286235392,[11, 8, 5, 0, 9, 6, 1]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨26024262018440960,[0, 9, 6, 3, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨441294733251584,[0, 9, 6, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(4716158501352293,9432317002704587),(389083076361564214,396157314113592655),(14148475504056880,17685594380071100),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(15069044353181679,17221764975064777),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 11, 8]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (894,4493,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(389083076361564214,396157314113592655),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(4716158501352293,9432317002704587),(389083076361564214,396157314113592655),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨21006483156518656,[6, 3, 11, 8, 4, 0, 9]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨30493291573173760,[8, 5, 0, 9, 6, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20557819308235520,[0, 9, 6, 1, 11, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(4716158501352293,9432317002704587),(389083076361564214,396157314113592655),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(15069044353181679,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (894,4510,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(382008838609535774,396157314113592655),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(2152720621883097,3229080932824645)]

def boxR15L : Box := [(0,2358079250676146),(382008838609535774,396157314113592655),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(2152720621883097,3229080932824645)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,2358079250676146),(382008838609535774,396157314113592655),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(2152720621883097,3229080932824645)]

def boxR15RL : Box := [(0,2358079250676146),(382008838609535774,389083076361564214),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(2152720621883097,3229080932824645)]

def boxR15RLL : Box := [(0,2358079250676146),(382008838609535774,389083076361564214),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(2152720621883097,3229080932824645)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(0,2358079250676146),(382008838609535774,389083076361564214),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(2152720621883097,3229080932824645)]

theorem exactR15RLR : native3View.lookup (894,4579,0,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,4579,0,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 3 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,2358079250676146),(389083076361564214,396157314113592655),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(2152720621883097,3229080932824645)]

def boxR15RRL : Box := [(0,2358079250676146),(389083076361564214,396157314113592655),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(2152720621883097,3229080932824645)]

theorem exactR15RRL : native3View.lookup (894,4579,1,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,4579,1,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(0,2358079250676146),(389083076361564214,396157314113592655),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(2152720621883097,3229080932824645)]

theorem exactR15RRR : native3View.lookup (894,4579,2,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,4579,2,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 3 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (894,4579,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0894B016
