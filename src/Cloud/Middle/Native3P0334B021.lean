import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0334B021
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(123799160660497704,127336279536511924),(0,14148475504056880),(0,5439393586742556),(9687242798473936,10763603109415485),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR00L : Box := [(9432317002704587,18864634005409174),(123799160660497704,127336279536511924),(0,14148475504056880),(0,5439393586742556),(9687242798473936,10763603109415485),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR00LL : Box := [(9432317002704587,18864634005409174),(123799160660497704,127336279536511924),(0,7074237752028440),(0,5439393586742556),(9687242798473936,10763603109415485),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR00LLL : Box := [(9432317002704587,18864634005409174),(123799160660497704,127336279536511924),(0,7074237752028440),(0,5439393586742556),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR00LLL : native3View.lookup (334,712,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,712,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(9432317002704587,18864634005409174),(123799160660497704,127336279536511924),(0,7074237752028440),(0,5439393586742556),(9687242798473936,10763603109415485),(-2719696793371279,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR00LLR : native3View.lookup (334,712,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,712,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(9432317002704587,18864634005409174),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,5439393586742556),(9687242798473936,10763603109415485),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR00LRL : Box := [(9432317002704587,18864634005409174),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,5439393586742556),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR00LRL : native3View.lookup (334,712,2,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,712,2,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(9432317002704587,18864634005409174),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,5439393586742556),(9687242798473936,10763603109415485),(-2719696793371279,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR00LRR : native3View.lookup (334,712,3,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,712,3,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(9432317002704587,18864634005409174),(123799160660497704,127336279536511924),(0,14148475504056880),(0,5439393586742556),(9687242798473936,10763603109415485),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (334,712,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,18864634005409174),(123799160660497704,127336279536511924),(14148475504056880,28296951008113761),(0,5439393586742556),(9687242798473936,10763603109415485),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR01L : Box := [(9432317002704587,18864634005409174),(123799160660497704,127336279536511924),(14148475504056880,28296951008113761),(0,5439393586742556),(9687242798473936,10763603109415485),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR01LL : Box := [(9432317002704587,18864634005409174),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(0,5439393586742556),(9687242798473936,10763603109415485),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR01LLL : Box := [(9432317002704587,18864634005409174),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(0,5439393586742556),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,0) .done .done) .done)

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(9432317002704587,18864634005409174),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(0,5439393586742556),(9687242798473936,10763603109415485),(-2719696793371279,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR01LLR : native3View.lookup (334,712,5,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,712,5,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(9432317002704587,18864634005409174),(123799160660497704,127336279536511924),(21222713256085320,28296951008113761),(0,5439393586742556),(9687242798473936,10763603109415485),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(9432317002704587,18864634005409174),(123799160660497704,127336279536511924),(14148475504056880,28296951008113761),(0,5439393586742556),(9687242798473936,10763603109415485),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (334,712,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(0,10878787173485113),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR02L : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(0,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR02LL : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(0,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR02LLL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(0,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨44159280991386880,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19900551113670144,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2959562585525760,[8, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨5038199347345152,[7, 0, 8, 2, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(0,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR02LLR : native3View.lookup (334,714,0,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,714,0,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 0 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(0,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] (.branch (2,0) .done (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)))

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨44159280991386880,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19900551113670144,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2959562585525760,[8, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨5038199347345152,[7, 0, 8, 2, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (334,714,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(0,10878787173485113),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR03L : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(0,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR03LL : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(0,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR03LLL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(0,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨44159280991386880,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19900551113670144,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2959562585525760,[8, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨5038199347345152,[7, 0, 8, 2, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(0,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR03LLR : native3View.lookup (334,714,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,714,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 0 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(0,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨44159280991386880,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19900551113670144,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2959562585525760,[8, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨5038199347345152,[7, 0, 8, 2, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (334,714,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(0,10878787173485113),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR04L : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(0,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR04LL : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(0,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR04LLL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(0,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨44159280991386880,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19900551113670144,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2959562585525760,[8, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨5038199347345152,[7, 0, 8, 2, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(0,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR04LLR : native3View.lookup (334,714,2,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,714,2,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 0 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(0,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨44159280991386880,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19900551113670144,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2959562585525760,[8, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨5038199347345152,[7, 0, 8, 2, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (334,714,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(0,10878787173485113),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR05L : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(0,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR05LL : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(0,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LLL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(0,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨44159280991386880,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19900551113670144,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2959562585525760,[8, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨5038199347345152,[7, 0, 8, 2, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(0,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR05LLR : native3View.lookup (334,714,3,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,714,3,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 0 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(0,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨44159280991386880,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19900551113670144,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2959562585525760,[8, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨5038199347345152,[7, 0, 8, 2, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (334,714,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(0,5439393586742556),(8610882487532388,9687242798473936),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR06L : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(0,5439393586742556),(8610882487532388,9687242798473936),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR06LL : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,7074237752028440),(0,5439393586742556),(8610882487532388,9687242798473936),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR06LLL : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,7074237752028440),(0,5439393586742556),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR06LLL : native3View.lookup (334,718,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,718,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,7074237752028440),(0,5439393586742556),(8610882487532388,9687242798473936),(-2719696793371279,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR06LLR : native3View.lookup (334,718,1,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,718,1,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,9687242798473936),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR06LRL : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR06LRL : native3View.lookup (334,718,2,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,718,2,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,9687242798473936),(-2719696793371279,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR06LRR : native3View.lookup (334,718,3,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,718,3,0),boxR06LRR,exactR06LRR,hit⟩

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

def boxR06R : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(0,5439393586742556),(8610882487532388,9687242798473936),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (334,718,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(0,7074237752028440),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07L : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(0,3537118876014220),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07RL : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR07RRL : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

theorem exactR07RRR : native3View.lookup (334,766,0,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,766,0,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (334,766,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(0,7074237752028440),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,0),(0,2152720621883097)]

def boxR08L : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(0,3537118876014220),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,0),(0,2152720621883097)]

def boxR08RL : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR08RLL : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

theorem exactR08RLR : native3View.lookup (334,766,1,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,766,1,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-1359848396685640,0),(0,2152720621883097)]

def boxR08RRL : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-1359848396685640,0),(0,1076360310941548)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR08RRR : native3View.lookup (334,766,2,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,766,2,0),boxR08RRR,exactR08RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (334,766,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(0,7074237752028440),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(0,3537118876014220),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR09RLL : native3View.lookup (334,766,3,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,766,3,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7, 12]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR09RRL : native3View.lookup (334,766,4,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,766,4,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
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

theorem source_R09 : hybridView.lookup (334,766,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,14148475504056880),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,0),(0,2152720621883097)]

def boxR10L : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,0),(0,2152720621883097)]

def boxR10LL : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR10LLL : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

theorem exactR10LLR : native3View.lookup (334,766,5,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,766,5,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-1359848396685640,0),(0,2152720621883097)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(10611356628042660,14148475504056880),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (334,766,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,14148475504056880),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11LL : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR11LLL : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR11LLL : native3View.lookup (334,766,6,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,766,6,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,2358079250676146),(122914880941494149,123799160660497704),(10611356628042660,14148475504056880),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (334,766,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12LL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12LRL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,3537118876014220),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12LRR : native3View.lookup (334,770,0,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,770,0,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR12RLL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,3537118876014220),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR12RLR : native3View.lookup (334,770,1,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,770,1,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,3537118876014220),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR12RRL : native3View.lookup (334,770,2,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,770,2,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR12RRR : native3View.lookup (334,770,3,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,770,3,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 2 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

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

theorem source_R12 : hybridView.lookup (334,770,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13LL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR13LLL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR13LLL : native3View.lookup (334,770,4,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,770,4,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13LRL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,0) .done (.branch (1,0) .done .done)) .done))

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 2 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR13RLL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR13RLL : native3View.lookup (334,770,5,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,770,5,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR13RRL : native3View.lookup (334,770,6,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,770,6,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 2 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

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

theorem source_R13 : hybridView.lookup (334,770,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR14LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LLL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (1,1) .done .done)))

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR14LLR : native3View.lookup (334,780,0,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,780,0,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR14LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7]⟩,(.rotate 6 .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (0,0) (.branch (1,0) .done (.branch (1,1) (.branch (0,3) .done .done) .done)) .done)))

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR14LRR : native3View.lookup (334,780,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,780,1,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR14RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14RLL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR14RLL : native3View.lookup (334,780,2,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,780,2,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR14RLR : native3View.lookup (334,780,3,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,780,3,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR14RRL : native3View.lookup (334,780,4,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,780,4,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR14RRR : native3View.lookup (334,780,5,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,780,5,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (334,780,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR15L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 5 true (.side 8 true) (.cut 0 4 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (2,3) (.branch (0,0) (.branch (0,1) .done (.branch (0,3) .done .done)) .done) .done) .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (334,780,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0334B021
