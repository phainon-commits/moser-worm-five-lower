import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0876B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (876,59,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR01LL : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨8052348358970880,[6, 3, 1, 8, 0]⟩,.terminal⟩,⟨⟨33199627297711616,[0, 6, 3, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30805618381245440,[3, 1, 8, 5, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨8052348358970880,[6, 3, 1, 8, 0]⟩,.terminal⟩,⟨⟨33199627297711616,[0, 6, 3, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30805618381245440,[3, 1, 8, 5, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (876,147,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 3, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR02RL : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR02RLL : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 3, 1, 8, 4, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,3) .done (.branch (2,1) .done (.branch (2,0) .done (.branch (1,1) .done .done)))) .done)

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (876,149,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 3, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR03RL : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR03RLL : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 3, 1, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

theorem exactR03RLR : native3View.lookup (876,149,0,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(876,149,0,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (876,149,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR04L : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 3, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR04RL : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR04RLL : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 3, 1, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

theorem exactR04RLR : native3View.lookup (876,151,0,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(876,151,0,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 10, 3, 1, 8, 4]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (876,151,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 3, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR05RL : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR05RLL : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

theorem exactR05RLR : native3View.lookup (876,151,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(876,151,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 3, 1, 8, 4]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (876,151,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(0,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (876,285,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR07LL : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR07LLL : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 8, 4, 5]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 8, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (876,285,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(0,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (876,348,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def boxR09LL : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def boxR09LLL : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 8, 4, 5]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 8, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (876,348,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def boxR10L : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def boxR10LL : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 3, 4, 8, 5]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 4, 8, 5]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def boxR10RL : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(-2152720621883098,0)]

def boxR10RLL : Box := [(0,9432317002704587),(367860363105478894,374934600857507334),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR10RLL : native3View.lookup (876,363,0,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(876,363,0,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR10RLR : native3View.lookup (876,363,1,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(876,363,1,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 1 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 8, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (876,363,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(382008838609535774,396157314113592655),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def boxR11L : Box := [(0,9432317002704587),(382008838609535774,396157314113592655),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def boxR11LL : Box := [(0,9432317002704587),(382008838609535774,396157314113592655),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 3, 4, 8, 5]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,0) .done .done)

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,9432317002704587),(382008838609535774,396157314113592655),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 4, 8, 5]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,9432317002704587),(382008838609535774,396157314113592655),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def boxR11RL : Box := [(0,9432317002704587),(382008838609535774,396157314113592655),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 3, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (1,3) (.branch (0,3) .done .done) .done) .done)

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(0,9432317002704587),(382008838609535774,396157314113592655),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 8]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (876,363,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def boxR12L : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def boxR12LL : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-1359848396685640,0),(-2152720621883098,0)]

def boxR12LLL : Box := [(0,9432317002704587),(367860363105478894,374934600857507334),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR12LLL : native3View.lookup (876,363,2,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(876,363,2,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR12LLR : native3View.lookup (876,363,3,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(876,363,3,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 1 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 8, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,9432317002704587),(367860363105478894,382008838609535774),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 8, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (876,363,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(382008838609535774,396157314113592655),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def boxR13L : Box := [(0,9432317002704587),(382008838609535774,396157314113592655),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def boxR13LL : Box := [(0,9432317002704587),(382008838609535774,396157314113592655),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 3, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,0) .done .done)

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,9432317002704587),(382008838609535774,396157314113592655),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 8, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,9432317002704587),(382008838609535774,396157314113592655),(0,3537118876014220),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 7, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (876,363,3,0) = some boxR13 := by native_decide
end FifthStrict.CloudMiddle.Native3P0876B000
