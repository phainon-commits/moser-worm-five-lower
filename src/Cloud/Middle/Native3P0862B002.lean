import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0862B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,1359848396685639),(0,4305441243766194)]

def boxR00L : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 4, 5]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(0,1359848396685639),(0,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (862,409,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,1359848396685639),(0,4305441243766194)]

def boxR01L : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) (.branch (1,0) .done (.branch (1,3) .done .done)) .done) .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(0,1359848396685639),(0,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (862,409,6,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,1359848396685639),(0,4305441243766194)]

def boxR02L : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR02LL : Box := [(14148475504056880,18864634005409174),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR02LLL : Box := [(14148475504056880,18864634005409174),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

theorem exactR02LLL : native3View.lookup (862,409,7,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,409,7,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(14148475504056880,18864634005409174),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

theorem exactR02LLR : native3View.lookup (862,409,8,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,409,8,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(14148475504056880,18864634005409174),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR02LRL : Box := [(14148475504056880,18864634005409174),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

theorem exactR02LRL : native3View.lookup (862,409,9,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,409,9,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(14148475504056880,18864634005409174),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

theorem exactR02LRR : native3View.lookup (862,409,10,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,409,10,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(0,1359848396685639),(0,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (862,409,7,0) = some boxR02 := by native_decide

def boxR03 : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

def boxR03L : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(0,1359848396685639),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

def boxR03RL : Box := [(14148475504056880,18864634005409174),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 5]⟩,(.cut 4 7 true (.side 11 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(14148475504056880,18864634005409174),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

def boxR03RRL : Box := [(14148475504056880,18864634005409174),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

theorem exactR03RRL : native3View.lookup (862,413,0,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,413,0,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(14148475504056880,18864634005409174),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

theorem exactR03RRR : native3View.lookup (862,413,1,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,413,1,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 5 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (862,413,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

def boxR04L : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(0,1359848396685639),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

def boxR04RL : Box := [(14148475504056880,18864634005409174),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

def boxR04RLL : Box := [(14148475504056880,18864634005409174),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

theorem exactR04RLL : native3View.lookup (862,413,2,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,413,2,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(14148475504056880,18864634005409174),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

theorem exactR04RLR : native3View.lookup (862,413,3,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,413,3,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(14148475504056880,18864634005409174),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

def boxR04RRL : Box := [(14148475504056880,18864634005409174),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(14148475504056880,18864634005409174),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

theorem exactR04RRR : native3View.lookup (862,413,4,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,413,4,0),boxR04RRR,exactR04RRR,hit⟩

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

theorem source_R04 : hybridView.lookup (862,413,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,1359848396685639),(0,4305441243766194)]

def boxR05L : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(0,1359848396685639),(0,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (862,413,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,1359848396685639),(0,4305441243766194)]

def boxR06L : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR06LL : Box := [(14148475504056880,18864634005409174),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR06LLL : Box := [(14148475504056880,18864634005409174),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

theorem exactR06LLL : native3View.lookup (862,413,5,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,413,5,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(14148475504056880,18864634005409174),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

theorem exactR06LLR : native3View.lookup (862,413,6,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,413,6,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(14148475504056880,18864634005409174),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR06LRL : Box := [(14148475504056880,18864634005409174),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

theorem exactR06LRL : native3View.lookup (862,413,7,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,413,7,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(14148475504056880,18864634005409174),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

theorem exactR06LRR : native3View.lookup (862,413,8,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,413,8,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(0,1359848396685639),(0,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (862,413,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR07L : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR07RL : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR07RRL : Box := [(14148475504056880,18864634005409174),(367860363105478894,374934600857507334),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(14148475504056880,18864634005409174),(374934600857507334,382008838609535774),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR07RRR : native3View.lookup (862,475,0,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,475,0,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 1 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (862,475,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR08L : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR08LL : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 4, 8, 5]⟩,(.cut 1 7 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal)) .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR08RL : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR08RRL : Box := [(14148475504056880,18864634005409174),(382008838609535774,389083076361564214),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR08RRL : native3View.lookup (862,475,1,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,475,1,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(14148475504056880,18864634005409174),(389083076361564214,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (862,475,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR09L : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR09RL : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR09RLL : Box := [(14148475504056880,18864634005409174),(382008838609535774,389083076361564214),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

theorem exactR09RLL : native3View.lookup (862,475,2,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,475,2,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(14148475504056880,18864634005409174),(389083076361564214,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

theorem exactR09RLR : native3View.lookup (862,475,3,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,475,3,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 1 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (862,475,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(16506554754733027,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR10L : Box := [(16506554754733027,18864634005409174),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR10LL : Box := [(16506554754733027,18864634005409174),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 1, 11, 4, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(16506554754733027,18864634005409174),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR10LRL : Box := [(16506554754733027,18864634005409174),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

theorem exactR10LRL : native3View.lookup (862,569,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,569,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(16506554754733027,18864634005409174),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR10LRR : native3View.lookup (862,569,1,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,569,1,0),boxR10LRR,exactR10LRR,hit⟩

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

def boxR10R : Box := [(16506554754733027,18864634005409174),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (862,569,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,18864634005409174),(367860363105478894,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR11L : Box := [(9432317002704587,18864634005409174),(367860363105478894,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR11LL : Box := [(9432317002704587,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR11LLL : Box := [(9432317002704587,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(9432317002704587,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

theorem exactR11LLR : native3View.lookup (862,633,0,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,633,0,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 5 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(9432317002704587,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR11LRL : Box := [(9432317002704587,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 4, 8, 5]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(9432317002704587,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

theorem exactR11LRR : native3View.lookup (862,633,1,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,633,1,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 5 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,18864634005409174),(367860363105478894,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR11RL : Box := [(9432317002704587,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(9432317002704587,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR11RRL : Box := [(9432317002704587,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 8, 5]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(9432317002704587,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(0,4305441243766194)]

theorem exactR11RRR : native3View.lookup (862,633,2,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,633,2,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 5 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (862,633,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(339563412097365133,367860363105478894),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(8159090380113834,10878787173485113),(0,4305441243766194)]

def boxR12L : Box := [(0,9432317002704587),(339563412097365133,367860363105478894),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(8159090380113834,10878787173485113),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨31349390083832832,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨1746452037253376,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨32878536249457408,[0, 3, 10, 11, 4]⟩,.terminal⟩,⟨⟨6083215667384320,[0, 2, 3, 11, 4]⟩,.terminal⟩] (.branch (2,0) (.branch (0,3) (.branch (0,0) .done (.branch (2,1) .done .done)) .done) .done)

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,9432317002704587),(339563412097365133,367860363105478894),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(8159090380113834,10878787173485113),(0,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 11, 4, 5]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (862,861,0,0) = some boxR12 := by native_decide
end FifthStrict.CloudMiddle.Native3P0862B002
