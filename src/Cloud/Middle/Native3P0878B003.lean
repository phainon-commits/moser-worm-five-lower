import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0878B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(385545957485549994,389083076361564214),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(385545957485549994,389083076361564214),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR00LL : Box := [(9432317002704587,14148475504056880),(385545957485549994,389083076361564214),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 3, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (1,0) (.branch (0,0) .done (.branch (1,1) .done .done)) .done) .done)

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(9432317002704587,14148475504056880),(385545957485549994,389083076361564214),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR00LRL : Box := [(9432317002704587,14148475504056880),(385545957485549994,389083076361564214),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(9432317002704587,14148475504056880),(385545957485549994,389083076361564214),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨42111885541598976,[1, 8, 12, 0, 9, 6]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11567119254581504,[9, 6, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7300920538291712,[0, 2, 3, 1, 11, 4]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨6946355218978816,[9, 6, 10, 1, 8, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4131313484476928,[0, 6, 1, 4]⟩,.terminal⟩] (.branch (1,3) (.branch (2,0) .done (.branch (1,0) (.branch (2,3) .done .done) .done)) .done)

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(9432317002704587,14148475504056880),(385545957485549994,389083076361564214),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨42111885541598976,[1, 8, 12, 0, 9, 6]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11567119254581504,[9, 6, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7300920538291712,[0, 2, 3, 1, 11, 4]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨6946355218978816,[9, 6, 10, 1, 8, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4131313484476928,[0, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (878,1215,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,18864634005409174),(339563412097365133,367860363105478894),(0,14148475504056880),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR01L : Box := [(14148475504056880,18864634005409174),(339563412097365133,367860363105478894),(0,14148475504056880),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR01LL : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR01LLL : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR01LLR : native3View.lookup (878,1222,0,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1222,0,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 3 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR01LRL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR01LRL : native3View.lookup (878,1222,1,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1222,1,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR01LRR : native3View.lookup (878,1222,2,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1222,2,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 3 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(14148475504056880,18864634005409174),(339563412097365133,367860363105478894),(0,14148475504056880),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4, 5]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (878,1222,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,18864634005409174),(339563412097365133,367860363105478894),(0,14148475504056880),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR02L : Box := [(14148475504056880,18864634005409174),(339563412097365133,367860363105478894),(0,14148475504056880),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR02LL : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR02LLL : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR02LLL : native3View.lookup (878,1222,3,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1222,3,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR02LLR : native3View.lookup (878,1222,4,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1222,4,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 3 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR02LRL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR02LRR : native3View.lookup (878,1222,5,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1222,5,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 3 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(14148475504056880,18864634005409174),(339563412097365133,367860363105478894),(0,14148475504056880),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RL : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RLL : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR02RLL : native3View.lookup (878,1222,6,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1222,6,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR02RLR : native3View.lookup (878,1222,7,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1222,7,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 3 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RRL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR02RRL : native3View.lookup (878,1222,8,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1222,8,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR02RRR : native3View.lookup (878,1222,9,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1222,9,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 3 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (878,1222,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(14148475504056880,18864634005409174),(367860363105478894,396157314113592655),(0,14148475504056880),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR03L : Box := [(14148475504056880,18864634005409174),(367860363105478894,396157314113592655),(0,14148475504056880),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR03LL : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR03LLL : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR03LLL : native3View.lookup (878,1222,10,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1222,10,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR03LLR : native3View.lookup (878,1222,11,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1222,11,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 3 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR03LRL : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR03LRR : native3View.lookup (878,1222,12,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1222,12,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 3 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(14148475504056880,18864634005409174),(367860363105478894,396157314113592655),(0,14148475504056880),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RL : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RLL : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR03RLR : native3View.lookup (878,1222,13,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1222,13,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 3 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RRL : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR03RRR : native3View.lookup (878,1222,14,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1222,14,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 3 hit with left | right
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

theorem source_R03 : hybridView.lookup (878,1222,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(14148475504056880,18864634005409174),(367860363105478894,396157314113592655),(0,14148475504056880),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR04L : Box := [(14148475504056880,18864634005409174),(367860363105478894,396157314113592655),(0,14148475504056880),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(14148475504056880,18864634005409174),(367860363105478894,396157314113592655),(0,14148475504056880),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RL : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RLL : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR04RLL : native3View.lookup (878,1222,15,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1222,15,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR04RLR : native3View.lookup (878,1222,16,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1222,16,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 3 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RRL : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR04RRL : native3View.lookup (878,1222,17,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1222,17,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR04RRR : native3View.lookup (878,1222,18,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1222,18,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 3 hit with left | right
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

theorem source_R04 : hybridView.lookup (878,1222,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 4, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR05RL : Box := [(9432317002704587,14148475504056880),(353711887601422013,360786125353450453),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨20078211056112896,[0, 6, 7, 1, 4]⟩,.terminal⟩,⟨⟨24887939182129664,[6, 1, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨25977870043716608,[2, 1, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1113573755968768,[4, 5, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(9432317002704587,14148475504056880),(360786125353450453,367860363105478894),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR05RRL : Box := [(9432317002704587,14148475504056880),(360786125353450453,367860363105478894),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR05RRL : native3View.lookup (878,1229,0,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1229,0,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(9432317002704587,14148475504056880),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR05RRR : native3View.lookup (878,1229,1,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1229,1,0),boxR05RRR,exactR05RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (878,1229,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR06L : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR06LL : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR06LLL : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

theorem exactR06LLR : native3View.lookup (878,1237,3,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1237,3,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨3716780009235968,[4, 12, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨36261002632962816,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨31202516342460416,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨877295053268736,[0, 9, 1, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(0,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR06RL : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR06RLL : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,4305441243766194),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

theorem exactR06RLR : native3View.lookup (878,1237,4,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1237,4,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(0,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨3716780009235968,[4, 12, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨36261002632962816,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨31202516342460416,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨877295053268736,[0, 9, 1, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (878,1237,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR07L : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR07LL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR07LLL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

theorem exactR07LLR : native3View.lookup (878,1237,5,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1237,5,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨3716780009235968,[4, 12, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨36261002632962816,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨31202516342460416,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨877295053268736,[0, 9, 1, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 4 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(0,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR07RL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) (.branch (2,1) .done .done) .done) .done))

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(0,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨3716780009235968,[4, 12, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨36261002632962816,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨31202516342460416,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨877295053268736,[0, 9, 1, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 4 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (878,1237,5,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR08L : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR08LL : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR08LLL : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 8, 4, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,0) (.branch (0,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done)) .done) .done)

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 8, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨3716780009235968,[4, 12, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨36261002632962816,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨31202516342460416,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨877295053268736,[0, 9, 1, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR08RL : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 4, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨3716780009235968,[4, 12, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨36261002632962816,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨31202516342460416,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨877295053268736,[0, 9, 1, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 4 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (878,1237,6,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR09L : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR09LL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR09LLL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

theorem exactR09LLL : native3View.lookup (878,1237,6,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1237,6,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨3716780009235968,[4, 12, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨36261002632962816,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨31202516342460416,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨877295053268736,[0, 9, 1, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 4 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR09RL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR09RLL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

theorem exactR09RLL : native3View.lookup (878,1237,7,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1237,7,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 6 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨3716780009235968,[4, 12, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨36261002632962816,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨31202516342460416,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨877295053268736,[0, 9, 1, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 4 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (878,1237,7,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def boxR10L : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 4, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (1,3) .done (.branch (2,3) .done (.branch (1,0) .done .done))) .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def boxR10RL : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 4, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (1,3) .done (.branch (1,0) .done (.branch (2,3) .done .done))) .done)

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 4 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (878,1241,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def boxR11L : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def boxR11LL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def boxR11LRL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-1359848396685640,0),(0,4305441243766194)]

theorem exactR11LRL : native3View.lookup (878,1241,0,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1241,0,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 4 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def boxR11RL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def boxR11RRL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(-1359848396685640,0),(0,4305441243766194)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,0) (.branch (1,0) .done .done) .done) .done))

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 3, 8, 4, 5, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (2,3) (.branch (1,3) .done .done) .done) .done)

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 4 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (878,1241,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-1359848396685640,0),(0,4305441243766194)]

def boxR12L : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-1359848396685640,0),(0,4305441243766194)]

def boxR12LL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def boxR12LLL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(0,4305441243766194),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 4, 5]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 4 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-1359848396685640,0),(0,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 8, 5]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-1359848396685640,0),(0,4305441243766194)]

def boxR12RL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 8, 4, 5]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-1359848396685640,0),(0,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 8, 5]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (878,1241,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def boxR13L : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(0,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(0,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def boxR13RL : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def boxR13RLL : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,4305441243766194),(-1359848396685640,0),(0,4305441243766194)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

theorem exactR13RLR : native3View.lookup (878,1241,1,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1241,1,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(0,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 4 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (878,1241,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def boxR14L : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(0,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def boxR14LL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(0,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def boxR14LLL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194),(-1359848396685640,0),(0,4305441243766194)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,5439393586742556),(0,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 4 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(0,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def boxR14RL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def boxR14RLL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,4305441243766194),(-1359848396685640,0),(0,4305441243766194)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

theorem exactR14RLR : native3View.lookup (878,1241,2,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1241,2,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(0,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 4 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (878,1241,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-1359848396685640,0),(0,4305441243766194)]

def boxR15L : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-1359848396685640,0),(0,4305441243766194)]

def boxR15LL : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-1359848396685640,0),(0,4305441243766194)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-1359848396685640,0),(0,4305441243766194)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 4, 5]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-1359848396685640,0),(0,4305441243766194)]

def boxR15RL : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-1359848396685640,0),(0,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-1359848396685640,0),(0,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 4 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (878,1241,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0878B003
