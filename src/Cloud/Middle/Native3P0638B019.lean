import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0638B019
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR00L : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR00LL : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR00LLL : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00LLL : native3View.lookup (638,3514,7,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3514,7,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR00LRL : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00LRL : native3View.lookup (638,3514,8,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3514,8,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR00RL : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 5, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) (.branch (1,0) (.branch (0,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done) .done) .done))

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (638,3514,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR01L : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR01LL : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR01LLL : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

theorem exactR01LLL : native3View.lookup (638,3514,9,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3514,9,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR01LRL : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

theorem exactR01LRL : native3View.lookup (638,3514,10,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3514,10,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 6 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR01RL : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR01RRL : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

theorem exactR01RRL : native3View.lookup (638,3514,11,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3514,11,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 6 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (638,3514,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR02L : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨45661535524210176,[4, 0, 2, 7, 3, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8890170648784640,[11, 5, 4, 12, 0, 9, 2, 1]⟩,(.cut 0 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨6659926813506304,[5, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4048989682825472,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4060240714671616,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨2736730653929728,[5, 6, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,3) (.branch (0,1) .done (.branch (1,3) .done (.branch (2,3) (.branch (1,2) (.branch (2,1) (.branch (2,0) .done .done) .done) .done) .done))) .done) .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR02RL : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR02RLL : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨45661535524210176,[4, 0, 2, 7, 3, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8890170648784640,[11, 5, 4, 12, 0, 9, 2, 1]⟩,(.cut 0 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨6659926813506304,[5, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4048989682825472,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4060240714671616,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨2736730653929728,[5, 6, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(9432317002704587,11790396253380733),(265283915701066510,268821034577080730),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

theorem exactR02RLR : native3View.lookup (638,3525,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3525,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 1 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨45661535524210176,[4, 0, 2, 7, 3, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8890170648784640,[11, 5, 4, 12, 0, 9, 2, 1]⟩,(.cut 0 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨6659926813506304,[5, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4048989682825472,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4060240714671616,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨2736730653929728,[5, 6, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,3) .done .done) .done)

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (638,3525,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(0,7074237752028440),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR03L : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(0,7074237752028440),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨45661535524210176,[4, 0, 2, 7, 3, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8890170648784640,[11, 5, 4, 12, 0, 9, 2, 1]⟩,(.cut 0 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨6659926813506304,[5, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4048989682825472,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4060240714671616,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨2736730653929728,[5, 6, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,3) (.branch (0,1) .done (.branch (1,3) .done (.branch (2,3) (.branch (1,2) (.branch (2,1) (.branch (2,0) .done .done) .done) .done) .done))) .done) .done)

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(0,7074237752028440),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR03RL : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(0,7074237752028440),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR03RLL : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(0,7074237752028440),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨45661535524210176,[4, 0, 2, 7, 3, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8890170648784640,[11, 5, 4, 12, 0, 9, 2, 1]⟩,(.cut 0 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨6659926813506304,[5, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4048989682825472,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4060240714671616,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨2736730653929728,[5, 6, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(9432317002704587,11790396253380733),(265283915701066510,268821034577080730),(0,7074237752028440),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

theorem exactR03RLR : native3View.lookup (638,3525,1,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3525,1,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(0,7074237752028440),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨45661535524210176,[4, 0, 2, 7, 3, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8890170648784640,[11, 5, 4, 12, 0, 9, 2, 1]⟩,(.cut 0 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨6659926813506304,[5, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4048989682825472,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4060240714671616,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨2736730653929728,[5, 6, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,3) (.branch (0,1) .done (.branch (1,3) .done (.branch (2,3) (.branch (1,2) (.branch (1,1) .done .done) .done) .done))) .done) .done)

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (638,3525,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(0,7074237752028440),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR04L : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(0,7074237752028440),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨45661535524210176,[4, 0, 2, 7, 3, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8890170648784640,[11, 5, 4, 12, 0, 9, 2, 1]⟩,(.cut 0 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨6659926813506304,[5, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4048989682825472,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4060240714671616,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨2736730653929728,[5, 6, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,3) (.branch (0,1) .done (.branch (1,3) .done (.branch (2,3) (.branch (1,1) .done .done) .done))) .done) .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(0,7074237752028440),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR04RL : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(0,7074237752028440),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 5]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (0,0) .done .done))) .done)

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(0,7074237752028440),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨45661535524210176,[4, 0, 2, 7, 3, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8890170648784640,[11, 5, 4, 12, 0, 9, 2, 1]⟩,(.cut 0 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨6659926813506304,[5, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4048989682825472,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4060240714671616,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨2736730653929728,[5, 6, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,3) (.branch (0,1) .done (.branch (2,3) (.branch (1,3) .done (.branch (1,1) .done .done)) .done)) .done) .done)

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (638,3525,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR05LL : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR05LLL : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

theorem exactR05LLL : native3View.lookup (638,3535,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3535,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 3, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 3 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 3, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,14148475504056880),(265283915701066510,268821034577080730),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (638,3535,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06LL : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06LLL : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR06LLL : native3View.lookup (638,3535,1,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3535,1,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR06LLR : native3View.lookup (638,3535,2,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3535,2,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 3 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06LRL : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR06LRL : native3View.lookup (638,3535,3,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3535,3,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR06LRR : native3View.lookup (638,3535,4,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3535,4,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 3 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(9432317002704587,14148475504056880),(265283915701066510,268821034577080730),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(9432317002704587,14148475504056880),(265283915701066510,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06RLL : Box := [(9432317002704587,14148475504056880),(265283915701066510,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR06RLL : native3View.lookup (638,3535,5,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3535,5,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(9432317002704587,14148475504056880),(265283915701066510,268821034577080730),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 3 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(9432317002704587,14148475504056880),(265283915701066510,268821034577080730),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(9432317002704587,14148475504056880),(265283915701066510,268821034577080730),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR06RRL : native3View.lookup (638,3535,6,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3535,6,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(9432317002704587,14148475504056880),(265283915701066510,268821034577080730),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 3 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (638,3535,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,4305441243766194)]

def boxR07L : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨24185169721965568,[3, 11, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨47872424315962368,[11, 4, 0, 9, 2, 1]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,4305441243766194)]

def boxR07RL : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,4305441243766194)]

def boxR07RLL : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,4305441243766194)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨24185169721965568,[3, 11, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨47872424315962368,[11, 4, 0, 9, 2, 1]⟩,.terminal⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,4305441243766194)]

theorem exactR07RLR : native3View.lookup (638,3566,0,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3566,0,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 4 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,4305441243766194)]

def boxR07RRL : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,6458161865649291),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,4305441243766194)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨24185169721965568,[3, 11, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨47872424315962368,[11, 4, 0, 9, 2, 1]⟩,.terminal⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 4 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (638,3566,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(0,4305441243766194)]

def boxR08L : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨24185169721965568,[3, 11, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨47872424315962368,[11, 4, 0, 9, 2, 1]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(0,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 5]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (638,3566,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR09L : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨39414613279062272,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨3555443408229120,[0, 2, 3, 4]⟩,.terminal⟩,⟨⟨29066469453206784,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨21067897429760,[4, 0, 9, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR09RL : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨39414613279062272,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨3555443408229120,[0, 2, 3, 4]⟩,.terminal⟩,⟨⟨29066469453206784,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨21067897429760,[4, 0, 9, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,0) (.branch (0,3) .done .done) .done))

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR09RRL : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

theorem exactR09RRL : native3View.lookup (638,3567,0,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3567,0,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

theorem exactR09RRR : native3View.lookup (638,3567,1,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3567,1,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (638,3567,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR10L : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR10LL : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR10LLL : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨30520431198928128,[1, 11, 5, 12, 0, 9, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29052686635963392,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1632085625531392,[0, 1, 8, 5]⟩,.terminal⟩,⟨⟨7446668406546688,[5, 0, 9, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3405722170958336,[0, 9, 1, 11, 5]⟩,.terminal⟩] (.branch (2,1) (.branch (1,3) .done .done) .done)

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 5, 6]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(0,5439393586742556),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨30520431198928128,[1, 11, 5, 12, 0, 9, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29052686635963392,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1632085625531392,[0, 1, 8, 5]⟩,.terminal⟩,⟨⟨7446668406546688,[5, 0, 9, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3405722170958336,[0, 9, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR10RL : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR10RLL : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨30520431198928128,[1, 11, 5, 12, 0, 9, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29052686635963392,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1632085625531392,[0, 1, 8, 5]⟩,.terminal⟩,⟨⟨7446668406546688,[5, 0, 9, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3405722170958336,[0, 9, 1, 11, 5]⟩,.terminal⟩] (.branch (2,1) (.branch (1,3) .done .done) .done)

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 5, 6]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨30520431198928128,[1, 11, 5, 12, 0, 9, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29052686635963392,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1632085625531392,[0, 1, 8, 5]⟩,.terminal⟩,⟨⟨7446668406546688,[5, 0, 9, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3405722170958336,[0, 9, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (638,3581,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR11L : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR11LL : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR11LLL : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

theorem exactR11LLL : native3View.lookup (638,3581,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3581,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(0,5439393586742556),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 4 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨30520431198928128,[1, 11, 5, 12, 0, 9, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29052686635963392,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1632085625531392,[0, 1, 8, 5]⟩,.terminal⟩,⟨⟨7446668406546688,[5, 0, 9, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3405722170958336,[0, 9, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR11RL : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR11RLL : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 5, 4, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

theorem exactR11RLR : native3View.lookup (638,3581,1,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3581,1,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 4 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨30520431198928128,[1, 11, 5, 12, 0, 9, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29052686635963392,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1632085625531392,[0, 1, 8, 5]⟩,.terminal⟩,⟨⟨7446668406546688,[5, 0, 9, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3405722170958336,[0, 9, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (638,3581,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(10878787173485113,21757574346970226),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR12L : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR12LL : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR12LLL : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨30520431198928128,[1, 11, 5, 12, 0, 9, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29052686635963392,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1632085625531392,[0, 1, 8, 5]⟩,.terminal⟩,⟨⟨7446668406546688,[5, 0, 9, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3405722170958336,[0, 9, 1, 11, 5]⟩,.terminal⟩] (.branch (2,1) (.branch (1,3) .done .done) .done)

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 5, 6]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨30520431198928128,[1, 11, 5, 12, 0, 9, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29052686635963392,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1632085625531392,[0, 1, 8, 5]⟩,.terminal⟩,⟨⟨7446668406546688,[5, 0, 9, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3405722170958336,[0, 9, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR12RL : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR12RLL : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨30520431198928128,[1, 11, 5, 12, 0, 9, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29052686635963392,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1632085625531392,[0, 1, 8, 5]⟩,.terminal⟩,⟨⟨7446668406546688,[5, 0, 9, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3405722170958336,[0, 9, 1, 11, 5]⟩,.terminal⟩] (.branch (2,1) (.branch (1,3) .done .done) .done)

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 4, 5, 6]⟩,.terminal⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨30520431198928128,[1, 11, 5, 12, 0, 9, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29052686635963392,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1632085625531392,[0, 1, 8, 5]⟩,.terminal⟩,⟨⟨7446668406546688,[5, 0, 9, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3405722170958336,[0, 9, 1, 11, 5]⟩,.terminal⟩] .done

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

theorem source_R12 : hybridView.lookup (638,3581,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR13L : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR13LL : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 4, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,0) .done (.branch (2,0) .done .done)) .done)

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨30520431198928128,[1, 11, 5, 12, 0, 9, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29052686635963392,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1632085625531392,[0, 1, 8, 5]⟩,.terminal⟩,⟨⟨7446668406546688,[5, 0, 9, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3405722170958336,[0, 9, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR13RL : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 4, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨30520431198928128,[1, 11, 5, 12, 0, 9, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29052686635963392,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1632085625531392,[0, 1, 8, 5]⟩,.terminal⟩,⟨⟨7446668406546688,[5, 0, 9, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3405722170958336,[0, 9, 1, 11, 5]⟩,.terminal⟩] .done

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

theorem source_R13 : hybridView.lookup (638,3581,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR14L : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨21055647009131264,[0, 7, 10, 11, 5]⟩,.terminal⟩,⟨⟨30975271552005888,[0, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨909269390679808,[0, 9, 7, 1, 5]⟩,.terminal⟩,⟨⟨10418379687007488,[0, 7, 8, 11, 5]⟩,.terminal⟩,⟨⟨8699026399103488,[0, 7, 10, 8, 5]⟩,.terminal⟩] (.branch (2,0) (.branch (1,3) .done .done) .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (638,3609,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR15L : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨21055647009131264,[0, 7, 10, 11, 5]⟩,.terminal⟩,⟨⟨30975271552005888,[0, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨909269390679808,[0, 9, 7, 1, 5]⟩,.terminal⟩,⟨⟨10418379687007488,[0, 7, 8, 11, 5]⟩,.terminal⟩,⟨⟨8699026399103488,[0, 7, 10, 8, 5]⟩,.terminal⟩] (.branch (2,0) (.branch (1,3) .done .done) .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,9432317002704587),(261746796825052290,265283915701066510),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (638,3609,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0638B019
