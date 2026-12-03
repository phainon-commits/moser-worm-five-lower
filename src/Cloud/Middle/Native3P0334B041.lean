import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0334B041
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR00L : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00LL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00LLL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR00LLL : native3View.lookup (334,1454,1,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1454,1,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00LLR : native3View.lookup (334,1454,2,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1454,2,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨64073510534501632,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨592600497951744,[2, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7391483005474560,[7, 0, 8, 2, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RLL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR00RLL : native3View.lookup (334,1454,3,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1454,3,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR00RLR : native3View.lookup (334,1454,4,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1454,4,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨64073510534501632,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨592600497951744,[2, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7391483005474560,[7, 0, 8, 2, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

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

theorem source_R00 : hybridView.lookup (334,1454,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR01L : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR01LL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 11, 4, 12, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨64073510534501632,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨592600497951744,[2, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7391483005474560,[7, 0, 8, 2, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR01RL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨64073510534501632,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨592600497951744,[2, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7391483005474560,[7, 0, 8, 2, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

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

theorem source_R01 : hybridView.lookup (334,1454,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR02L : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR02LL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨64073510534501632,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨592600497951744,[2, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7391483005474560,[7, 0, 8, 2, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR02RL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨64073510534501632,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨592600497951744,[2, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7391483005474560,[7, 0, 8, 2, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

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

theorem source_R02 : hybridView.lookup (334,1454,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LLL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR03LLL : native3View.lookup (334,1454,5,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1454,5,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03LLR : native3View.lookup (334,1454,6,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1454,6,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨64073510534501632,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨592600497951744,[2, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7391483005474560,[7, 0, 8, 2, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RLL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR03RLL : native3View.lookup (334,1454,7,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1454,7,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨64073510534501632,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨592600497951744,[2, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7391483005474560,[7, 0, 8, 2, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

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

theorem source_R03 : hybridView.lookup (334,1454,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR04L : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR04RRL : native3View.lookup (334,1473,0,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1473,0,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR04RRR : native3View.lookup (334,1473,1,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1473,1,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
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

theorem source_R04 : hybridView.lookup (334,1473,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(0,3537118876014220),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05LRR : native3View.lookup (334,1473,2,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1473,2,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 2 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(0,3537118876014220),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RRL : native3View.lookup (334,1473,3,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1473,3,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (334,1473,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR06RRL : native3View.lookup (334,1473,4,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1473,4,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR06RRR : native3View.lookup (334,1473,5,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1473,5,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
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

theorem source_R06 : hybridView.lookup (334,1473,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(14148475504056880,18864634005409174),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(14148475504056880,18864634005409174),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(14148475504056880,18864634005409174),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(14148475504056880,18864634005409174),(127336279536511924,130873398412526144),(0,3537118876014220),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(14148475504056880,18864634005409174),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,0) .done .done) .done)

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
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

theorem source_R07 : hybridView.lookup (334,1476,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,18864634005409174),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR08L : Box := [(14148475504056880,18864634005409174),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08LL : Box := [(14148475504056880,18864634005409174),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(14148475504056880,18864634005409174),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(14148475504056880,18864634005409174),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(14148475504056880,18864634005409174),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(14148475504056880,18864634005409174),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (334,1476,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR09L : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09LL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09LRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR09LRL : native3View.lookup (334,1490,0,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1490,0,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨14260088421847296,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨38465999400714240,[0, 8, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15426684684325632,[2, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨3904821531040768,[4, 7, 0, 8, 2, 1]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 0 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR09RRL : native3View.lookup (334,1490,1,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1490,1,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨14260088421847296,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨38465999400714240,[0, 8, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15426684684325632,[2, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨3904821531040768,[4, 7, 0, 8, 2, 1]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 0 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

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

theorem source_R09 : hybridView.lookup (334,1490,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR10RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR10RLL : native3View.lookup (334,1490,2,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1490,2,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨14260088421847296,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨38465999400714240,[0, 8, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15426684684325632,[2, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨3904821531040768,[4, 7, 0, 8, 2, 1]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 0 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR10RRL : native3View.lookup (334,1490,3,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1490,3,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨14260088421847296,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨38465999400714240,[0, 8, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15426684684325632,[2, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨3904821531040768,[4, 7, 0, 8, 2, 1]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 0 hit with left | right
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

theorem source_R10 : hybridView.lookup (334,1490,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR11L : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11LL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR11LLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR11LLL : native3View.lookup (334,1490,4,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1490,4,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨14260088421847296,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨38465999400714240,[0, 8, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15426684684325632,[2, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨3904821531040768,[4, 7, 0, 8, 2, 1]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 0 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11LRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11LRL : native3View.lookup (334,1490,5,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1490,5,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨14260088421847296,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨38465999400714240,[0, 8, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15426684684325632,[2, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨3904821531040768,[4, 7, 0, 8, 2, 1]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 0 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (334,1490,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(0,14148475504056880),(0,5439393586742556),(11839963420357033,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(0,7074237752028440),(0,5439393586742556),(11839963420357033,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR12LL : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(0,7074237752028440),(0,5439393586742556),(11839963420357033,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(0,7074237752028440),(0,5439393586742556),(11839963420357033,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR12LRL : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(11839963420357033,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(11839963420357033,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR12LRR : native3View.lookup (334,1505,0,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1505,0,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 3 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,5439393586742556),(11839963420357033,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR12RL : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,5439393586742556),(11839963420357033,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12RLL : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(11839963420357033,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(11839963420357033,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR12RLR : native3View.lookup (334,1505,1,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1505,1,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 3 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,5439393586742556),(11839963420357033,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RRL : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(11839963420357033,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(11839963420357033,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR12RRR : native3View.lookup (334,1505,2,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1505,2,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 3 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (334,1505,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,8610882487532388)]

def boxR13L : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LL : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(0,14148475504056880),(0,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LLL : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(0,7074237752028440),(0,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR13LLL : native3View.lookup (334,1507,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1507,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(0,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(0,14148475504056880),(0,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LRL : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(0,7074237752028440),(0,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR13LRL : native3View.lookup (334,1507,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1507,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (0,0) .done (.branch (1,0) (.branch (0,1) .done (.branch (2,0) .done (.branch (0,3) (.branch (2,3) .done (.branch (1,1) (.branch (1,3) .done .done) .done)) .done))) .done)) .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (334,1507,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(0,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR14L : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(0,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(0,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (334,1507,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(0,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,8610882487532388)]

def boxR15L : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(0,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done (.branch (2,0) .done .done)) .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(0,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (334,1507,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0334B041
