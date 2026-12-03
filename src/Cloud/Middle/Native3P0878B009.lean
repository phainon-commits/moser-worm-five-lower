import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0878B009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR00L : Box := [(16506554754733027,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR00LL : Box := [(16506554754733027,18864634005409174),(382008838609535774,389083076361564214),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR00LLL : Box := [(16506554754733027,18864634005409174),(382008838609535774,389083076361564214),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR00LLL : native3View.lookup (878,1359,11,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1359,11,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(16506554754733027,18864634005409174),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR00LLR : native3View.lookup (878,1359,12,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1359,12,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(16506554754733027,18864634005409174),(389083076361564214,396157314113592655),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR00LRL : Box := [(16506554754733027,18864634005409174),(389083076361564214,396157314113592655),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR00LRL : native3View.lookup (878,1359,13,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1359,13,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(16506554754733027,18864634005409174),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR00LRR : native3View.lookup (878,1359,14,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1359,14,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(16506554754733027,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 8, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (878,1359,6,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,16506554754733027),(382008838609535774,389083076361564214),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def boxR01L : Box := [(14148475504056880,16506554754733027),(382008838609535774,389083076361564214),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨29414115961677312,[5, 0, 9, 6, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5619109213752832,[5, 0, 2, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3388460799854336,[0, 6, 1, 4]⟩,.terminal⟩,⟨⟨3156577767913472,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨10175424877140992,[0, 6, 1, 8, 12]⟩,.terminal⟩,⟨⟨20303905417588992,[0, 9, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(14148475504056880,16506554754733027),(382008838609535774,389083076361564214),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def boxR01RL : Box := [(14148475504056880,16506554754733027),(382008838609535774,389083076361564214),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def boxR01RLL : Box := [(14148475504056880,16506554754733027),(382008838609535774,389083076361564214),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨29414115961677312,[5, 0, 9, 6, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5619109213752832,[5, 0, 2, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3388460799854336,[0, 6, 1, 4]⟩,.terminal⟩,⟨⟨3156577767913472,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨10175424877140992,[0, 6, 1, 8, 12]⟩,.terminal⟩,⟨⟨20303905417588992,[0, 9, 6, 1, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,1) (.branch (1,0) .done (.branch (2,0) .done (.branch (2,3) .done .done))) .done))

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(14148475504056880,16506554754733027),(382008838609535774,389083076361564214),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 10, 1, 8, 4, 12]⟩,(.cut 4 8 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(14148475504056880,16506554754733027),(382008838609535774,389083076361564214),(0,7074237752028440),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨29414115961677312,[5, 0, 9, 6, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5619109213752832,[5, 0, 2, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3388460799854336,[0, 6, 1, 4]⟩,.terminal⟩,⟨⟨3156577767913472,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨10175424877140992,[0, 6, 1, 8, 12]⟩,.terminal⟩,⟨⟨20303905417588992,[0, 9, 6, 1, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (878,1366,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(16506554754733027,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR02L : Box := [(16506554754733027,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR02LL : Box := [(16506554754733027,18864634005409174),(367860363105478894,374934600857507334),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR02LLL : Box := [(16506554754733027,18864634005409174),(367860363105478894,374934600857507334),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(16506554754733027,18864634005409174),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 3, 8, 4, 5]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(16506554754733027,18864634005409174),(374934600857507334,382008838609535774),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR02LRL : Box := [(16506554754733027,18864634005409174),(374934600857507334,382008838609535774),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR02LRL : native3View.lookup (878,1377,0,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1377,0,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(16506554754733027,18864634005409174),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 3, 8, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(16506554754733027,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RL : Box := [(16506554754733027,18864634005409174),(367860363105478894,374934600857507334),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(16506554754733027,18864634005409174),(374934600857507334,382008838609535774),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RRL : Box := [(16506554754733027,18864634005409174),(374934600857507334,382008838609535774),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(16506554754733027,18864634005409174),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 8, 4, 5]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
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

theorem source_R02 : hybridView.lookup (878,1377,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(16506554754733027,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR03L : Box := [(16506554754733027,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(16506554754733027,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RL : Box := [(16506554754733027,18864634005409174),(367860363105478894,374934600857507334),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 8, 4, 5]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(16506554754733027,18864634005409174),(374934600857507334,382008838609535774),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RRL : Box := [(16506554754733027,18864634005409174),(374934600857507334,382008838609535774),(0,7074237752028440),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(16506554754733027,18864634005409174),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 8, 4, 5]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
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

theorem source_R03 : hybridView.lookup (878,1377,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(16506554754733027,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR04L : Box := [(16506554754733027,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR04LL : Box := [(16506554754733027,18864634005409174),(367860363105478894,374934600857507334),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR04LLL : Box := [(16506554754733027,18864634005409174),(367860363105478894,374934600857507334),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR04LLL : native3View.lookup (878,1377,1,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1377,1,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(16506554754733027,18864634005409174),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR04LLR : native3View.lookup (878,1377,2,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1377,2,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(16506554754733027,18864634005409174),(374934600857507334,382008838609535774),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR04LRL : Box := [(16506554754733027,18864634005409174),(374934600857507334,382008838609535774),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,3) .done (.branch (1,1) .done (.branch (1,0) (.branch (2,0) .done (.branch (2,1) .done .done)) .done))) .done)

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(16506554754733027,18864634005409174),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR04LRR : native3View.lookup (878,1377,3,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1377,3,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 2 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(16506554754733027,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,1) .done (.branch (2,3) .done (.branch (1,3) .done .done))) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (878,1377,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(16506554754733027,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR05L : Box := [(16506554754733027,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR05LL : Box := [(16506554754733027,18864634005409174),(382008838609535774,389083076361564214),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR05LLL : Box := [(16506554754733027,18864634005409174),(382008838609535774,389083076361564214),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR05LLL : native3View.lookup (878,1377,4,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1377,4,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(16506554754733027,18864634005409174),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR05LLR : native3View.lookup (878,1377,5,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1377,5,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(16506554754733027,18864634005409174),(389083076361564214,396157314113592655),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR05LRL : Box := [(16506554754733027,18864634005409174),(389083076361564214,396157314113592655),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR05LRL : native3View.lookup (878,1377,6,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1377,6,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(16506554754733027,18864634005409174),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR05LRR : native3View.lookup (878,1377,7,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1377,7,0),boxR05LRR,exactR05LRR,hit⟩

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

def boxR05R : Box := [(16506554754733027,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RL : Box := [(16506554754733027,18864634005409174),(382008838609535774,389083076361564214),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RLL : Box := [(16506554754733027,18864634005409174),(382008838609535774,389083076361564214),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR05RLL : native3View.lookup (878,1377,8,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1377,8,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(16506554754733027,18864634005409174),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR05RLR : native3View.lookup (878,1377,9,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1377,9,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(16506554754733027,18864634005409174),(389083076361564214,396157314113592655),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RRL : Box := [(16506554754733027,18864634005409174),(389083076361564214,396157314113592655),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR05RRL : native3View.lookup (878,1377,10,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1377,10,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(16506554754733027,18864634005409174),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR05RRR : native3View.lookup (878,1377,11,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1377,11,0),boxR05RRR,exactR05RRR,hit⟩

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

theorem source_R05 : hybridView.lookup (878,1377,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(16506554754733027,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR06L : Box := [(16506554754733027,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(16506554754733027,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RL : Box := [(16506554754733027,18864634005409174),(382008838609535774,389083076361564214),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RLL : Box := [(16506554754733027,18864634005409174),(382008838609535774,389083076361564214),(0,7074237752028440),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR06RLL : native3View.lookup (878,1377,12,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1377,12,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(16506554754733027,18864634005409174),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR06RLR : native3View.lookup (878,1377,13,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1377,13,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(16506554754733027,18864634005409174),(389083076361564214,396157314113592655),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RRL : Box := [(16506554754733027,18864634005409174),(389083076361564214,396157314113592655),(0,7074237752028440),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR06RRL : native3View.lookup (878,1377,14,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1377,14,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(16506554754733027,18864634005409174),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR06RRR : native3View.lookup (878,1377,15,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1377,15,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (878,1377,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(16506554754733027,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR07L : Box := [(16506554754733027,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR07LL : Box := [(16506554754733027,18864634005409174),(382008838609535774,389083076361564214),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR07LLL : Box := [(16506554754733027,18864634005409174),(382008838609535774,389083076361564214),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,3) .done (.branch (1,1) .done (.branch (1,0) .done .done))) .done)

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(16506554754733027,18864634005409174),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 3, 8, 4, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,0) (.branch (2,0) .done (.branch (2,1) (.branch (0,3) (.branch (0,0) .done .done) .done) .done)) .done)) .done)

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 2 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(16506554754733027,18864634005409174),(389083076361564214,396157314113592655),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(16506554754733027,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 8, 4, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (878,1377,5,0) = some boxR07 := by native_decide

def boxR08 : Box := [(16506554754733027,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR08L : Box := [(16506554754733027,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 3, 8, 4, 12]⟩,(.cut 2 8 true (.side 10 true) (.cut 3 6 true (.side 8 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(16506554754733027,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 8, 4]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (878,1377,6,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(339563412097365133,367860363105478894),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR09L : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR09LL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨235707028259072,[0, 9, 3, 1, 4]⟩,.terminal⟩,⟨⟨44739307334033408,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨27082579675635456,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 3, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (878,1489,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(339563412097365133,367860363105478894),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR10L : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR10LL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨235707028259072,[0, 9, 3, 1, 4]⟩,.terminal⟩,⟨⟨44739307334033408,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨27082579675635456,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR10LRL : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(28296951008113761,42445426512170641),(10878787173485113,16318180760227669),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR10LRL : native3View.lookup (878,1489,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1489,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(28296951008113761,42445426512170641),(16318180760227669,21757574346970226),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨235707028259072,[0, 9, 3, 1, 4]⟩,.terminal⟩,⟨⟨44739307334033408,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨27082579675635456,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 3 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR10RL : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨235707028259072,[0, 9, 3, 1, 4]⟩,.terminal⟩,⟨⟨44739307334033408,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨27082579675635456,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR10RRL : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(28296951008113761,42445426512170641),(10878787173485113,16318180760227669),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 3, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done (.branch (1,0) (.branch (2,3) .done .done) .done)))

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(28296951008113761,42445426512170641),(16318180760227669,21757574346970226),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨235707028259072,[0, 9, 3, 1, 4]⟩,.terminal⟩,⟨⟨44739307334033408,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨27082579675635456,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 3 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (878,1489,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(367860363105478894,396157314113592655),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR11L : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR11LL : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨44739307334033408,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨27082579675635456,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨235707028259072,[0, 9, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 3, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (2,1) .done .done) .done))

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 3, 1, 11, 4, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,3) (.branch (2,1) .done .done) .done))

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (878,1539,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(367860363105478894,396157314113592655),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388)]

def boxR12L : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388)]

def boxR12LL : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨44739307334033408,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨27082579675635456,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨235707028259072,[0, 9, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR12LRL : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(28296951008113761,42445426512170641),(10878787173485113,16318180760227669),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR12LRL : native3View.lookup (878,1539,0,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1539,0,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(28296951008113761,42445426512170641),(16318180760227669,21757574346970226),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨44739307334033408,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨27082579675635456,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨235707028259072,[0, 9, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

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

def boxR12R : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388)]

def boxR12RL : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨44739307334033408,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨27082579675635456,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨235707028259072,[0, 9, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR12RRL : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(28296951008113761,42445426512170641),(10878787173485113,16318180760227669),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR12RRL : native3View.lookup (878,1539,1,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1539,1,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(28296951008113761,42445426512170641),(16318180760227669,21757574346970226),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨44739307334033408,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨27082579675635456,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨235707028259072,[0, 9, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (878,1539,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(367860363105478894,396157314113592655),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388)]

def boxR13L : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388)]

def boxR13LL : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨44739307334033408,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨27082579675635456,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨235707028259072,[0, 9, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR13LRL : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(28296951008113761,42445426512170641),(10878787173485113,16318180760227669),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR13LRL : native3View.lookup (878,1539,2,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1539,2,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(28296951008113761,42445426512170641),(16318180760227669,21757574346970226),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨44739307334033408,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨27082579675635456,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨235707028259072,[0, 9, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 3 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388)]

def boxR13RL : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨44739307334033408,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨27082579675635456,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨235707028259072,[0, 9, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR13RRL : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(28296951008113761,42445426512170641),(10878787173485113,16318180760227669),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR13RRL : native3View.lookup (878,1539,3,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1539,3,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(28296951008113761,42445426512170641),(16318180760227669,21757574346970226),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨44739307334033408,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨27082579675635456,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨235707028259072,[0, 9, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 3 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (878,1539,2,0) = some boxR13 := by native_decide
end FifthStrict.CloudMiddle.Native3P0878B009
