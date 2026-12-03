import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B027
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR00L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR00LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR00LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR00LLL : native3View.lookup (270,7698,19,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7698,19,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR00LLR : native3View.lookup (270,7698,20,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7698,20,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 3 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR00LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR00LRL : native3View.lookup (270,7698,21,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7698,21,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR00LRR : native3View.lookup (270,7698,22,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7698,22,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 3 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR00RLL : native3View.lookup (270,7698,23,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7698,23,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR00RLR : native3View.lookup (270,7698,24,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7698,24,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,7698,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR01L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR01LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR01LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR01LLL : native3View.lookup (270,7698,25,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7698,25,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR01LLR : native3View.lookup (270,7698,26,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7698,26,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 3 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 5 true (.side 8 true) (.cut 0 4 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,7698,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR02L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR02LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR02LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR02LLL : native3View.lookup (270,7698,27,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7698,27,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR02LLR : native3View.lookup (270,7698,28,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7698,28,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 3 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 5 true (.side 8 true) (.cut 0 4 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,7698,5,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR03LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR03LLL : native3View.lookup (270,7701,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7701,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03LLR : native3View.lookup (270,7701,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7701,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨68965029359278336,[7, 0, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3092564678649600,[7, 0, 8, 5, 1, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,7701,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04LLR : native3View.lookup (270,7701,2,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7701,2,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR04RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR04RLL : native3View.lookup (270,7701,3,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7701,3,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04RLR : native3View.lookup (270,7701,4,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7701,4,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04RRL : native3View.lookup (270,7701,5,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7701,5,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RRR : native3View.lookup (270,7701,6,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7701,6,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,7701,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR05LLL : native3View.lookup (270,7701,7,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7701,7,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05LLR : native3View.lookup (270,7701,8,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7701,8,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR05LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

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

def boxR05R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨68965029359278336,[7, 0, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3092564678649600,[7, 0, 8, 5, 1, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,7701,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR06LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) .done (.branch (2,0) .done .done))

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (0,1) .done .done))) .done) .done)

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR06LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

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

def boxR06R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR06RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR06RLL : native3View.lookup (270,7701,9,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7701,9,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06RLR : native3View.lookup (270,7701,10,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7701,10,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 11, 4, 7]⟩,(.rotate 8 .terminal)⟩] (.branch (2,3) (.branch (1,0) .done (.branch (2,0) (.branch (1,1) .done (.branch (0,1) (.branch (0,0) (.branch (0,3) .done .done) .done) .done)) .done)) .done)

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR06RRR : native3View.lookup (270,7701,11,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7701,11,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,7701,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR07L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR07LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR07LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR07LLL : native3View.lookup (270,7701,12,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7701,12,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR07LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR07LRL : native3View.lookup (270,7701,13,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7701,13,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨68965029359278336,[7, 0, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3092564678649600,[7, 0, 8, 5, 1, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,7701,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR08L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (1,1) .done (.branch (1,0) .done (.branch (0,1) (.branch (2,0) (.branch (0,0) .done .done) .done) .done))) .done) .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR08RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR08RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR08RLL : native3View.lookup (270,7701,14,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7701,14,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7, 12, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR08RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR08RRL : native3View.lookup (270,7701,15,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7701,15,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7, 12, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 8 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,7701,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(6458161865649291,7534522176590839),(-5439393586742557,0),(0,4305441243766194)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-5439393586742557,0),(0,4305441243766194)]

def boxR09LL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09LLL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,0) .done .done) .done)

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR09LLR : native3View.lookup (270,7708,0,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7708,0,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 8 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,4305441243766194)]

def boxR09LRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 4, 7]⟩,(.rotate 5 .terminal)⟩] (.branch (0,1) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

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

def boxR09R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-5439393586742557,0),(0,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨70575139217414912,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨1482454820513024,[8, 5, 1, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,7708,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(6458161865649291,7534522176590839),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10LLL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR10LLL : native3View.lookup (270,7708,1,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7708,1,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,1) (.branch (2,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (2,0) .done .done))) .done) .done) .done)

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,4305441243766194)]

def boxR10LRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done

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

def boxR10R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨70575139217414912,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨1482454820513024,[8, 5, 1, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,7708,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(6458161865649291,7534522176590839),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7, 9]⟩,(.rotate 2 .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done) .done) .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨70575139217414912,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨1482454820513024,[8, 5, 1, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,7708,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(-16318180760227671,-10878787173485114),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨30668242468256512,[1, 6, 4, 7, 0, 2, 3]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27046713061302016,[1, 6, 4, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1448269686487040,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7187407898087680,[7, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5706960923794688,[2, 1, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR12RL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-16318180760227671,-10878787173485114),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR12RLL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨30668242468256512,[1, 6, 4, 7, 0, 2, 3]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27046713061302016,[1, 6, 4, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1448269686487040,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7187407898087680,[7, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5706960923794688,[2, 1, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR12RLR : native3View.lookup (270,7776,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7776,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 3 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR12RRL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨30668242468256512,[1, 6, 4, 7, 0, 2, 3]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27046713061302016,[1, 6, 4, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1448269686487040,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7187407898087680,[7, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5706960923794688,[2, 1, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR12RRR : native3View.lookup (270,7776,1,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7776,1,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 3 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,7776,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR13L : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(-16318180760227671,-10878787173485114),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨30668242468256512,[1, 6, 4, 7, 0, 2, 3]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27046713061302016,[1, 6, 4, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1448269686487040,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7187407898087680,[7, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5706960923794688,[2, 1, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR13RL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-16318180760227671,-10878787173485114),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR13RLL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨30668242468256512,[1, 6, 4, 7, 0, 2, 3]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27046713061302016,[1, 6, 4, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1448269686487040,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7187407898087680,[7, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5706960923794688,[2, 1, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,1) (.branch (2,3) .done .done) .done) .done)

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 3 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR13RRL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨30668242468256512,[1, 6, 4, 7, 0, 2, 3]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27046713061302016,[1, 6, 4, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1448269686487040,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7187407898087680,[7, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5706960923794688,[2, 1, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR13RRR : native3View.lookup (270,7776,2,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7776,2,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 3 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,7776,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14LLL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR14LLR : native3View.lookup (270,7784,0,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7784,0,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14LRL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR14LRL : native3View.lookup (270,7784,1,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7784,1,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR14LRR : native3View.lookup (270,7784,2,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7784,2,0),boxR14LRR,exactR14LRR,hit⟩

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

def boxR14R : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RLL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,7784,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR15L : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15LL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15LLL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR15LLL : native3View.lookup (270,7784,5,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7784,5,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR15LLR : native3View.lookup (270,7784,6,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7784,6,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15LRL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR15LRL : native3View.lookup (270,7784,7,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7784,7,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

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

theorem source_R15 : hybridView.lookup (270,7784,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B027
