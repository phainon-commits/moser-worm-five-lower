import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0638B008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR00L : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR00RL : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR00RLL : Box := [(16506554754733027,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR00RLL : native3View.lookup (638,2068,5,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2068,5,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR00RLR : native3View.lookup (638,2068,6,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2068,6,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 1 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (638,2068,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR01L : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR01RL : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR01RLL : Box := [(16506554754733027,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR01RLL : native3View.lookup (638,2068,7,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2068,7,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR01RLR : native3View.lookup (638,2068,8,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2068,8,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (638,2068,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR02L : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(0,2719696793371278),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 3, 11, 4, 5, 6]⟩,(.cut 3 9 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR02RL : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 10, 1, 3, 4, 6]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) .done (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done))

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 3, 11, 4, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (638,2069,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR03L : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR03LL : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR03LLL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR03LLL : native3View.lookup (638,2069,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2069,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR03LLR : native3View.lookup (638,2069,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2069,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03LRL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR03LRL : native3View.lookup (638,2069,2,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2069,2,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 1 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR03RL : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR03RLL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 3, 5, 4]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR03RLR : native3View.lookup (638,2069,3,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2069,3,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 3, 11, 5, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR03RRR : native3View.lookup (638,2069,4,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2069,4,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 1 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (638,2069,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(254672559073023850,258209677949038070),(0,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR04L : Box := [(0,9432317002704587),(254672559073023850,258209677949038070),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨11097775839513600,[0, 7, 8, 1, 4]⟩,.terminal⟩,⟨⟨42991239123058432,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16512545385580032,[0, 7, 1, 4]⟩,.terminal⟩,⟨⟨1456033689775872,[0, 7, 1, 4, 6]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,9432317002704587),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4, 6]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (638,2071,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05L : Box := [(0,9432317002704587),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨11097775839513600,[0, 7, 8, 1, 4]⟩,.terminal⟩,⟨⟨42991239123058432,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16512545385580032,[0, 7, 1, 4]⟩,.terminal⟩,⟨⟨1456033689775872,[0, 7, 1, 4, 6]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,9432317002704587),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4, 6]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (638,2071,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR06L : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨11097775839513600,[0, 7, 8, 1, 4]⟩,.terminal⟩,⟨⟨42991239123058432,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16512545385580032,[0, 7, 1, 4]⟩,.terminal⟩,⟨⟨1456033689775872,[0, 7, 1, 4, 6]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR06RL : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(0,2719696793371278),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 4, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR06RRL : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR06RRL : native3View.lookup (638,2071,0,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2071,0,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (638,2071,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR07L : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨11097775839513600,[0, 7, 8, 1, 4]⟩,.terminal⟩,⟨⟨42991239123058432,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16512545385580032,[0, 7, 1, 4]⟩,.terminal⟩,⟨⟨1456033689775872,[0, 7, 1, 4, 6]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR07RL : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(0,2719696793371278),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 11, 4, 6]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR07RRL : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR07RRL : native3View.lookup (638,2071,1,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2071,1,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR07RRR : native3View.lookup (638,2071,2,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2071,2,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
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

theorem source_R07 : hybridView.lookup (638,2071,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(254672559073023850,258209677949038070),(0,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR08L : Box := [(0,9432317002704587),(254672559073023850,258209677949038070),(0,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR08LL : Box := [(0,9432317002704587),(254672559073023850,258209677949038070),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨11097775839513600,[0, 7, 8, 1, 4]⟩,.terminal⟩,⟨⟨42991239123058432,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16512545385580032,[0, 7, 1, 4]⟩,.terminal⟩,⟨⟨1456033689775872,[0, 7, 1, 4, 6]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(0,9432317002704587),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR08LRL : Box := [(0,9432317002704587),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR08LRL : native3View.lookup (638,2071,3,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2071,3,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(0,9432317002704587),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 3, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 8 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,9432317002704587),(254672559073023850,258209677949038070),(0,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR08RL : Box := [(0,9432317002704587),(254672559073023850,258209677949038070),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨11097775839513600,[0, 7, 8, 1, 4]⟩,.terminal⟩,⟨⟨42991239123058432,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16512545385580032,[0, 7, 1, 4]⟩,.terminal⟩,⟨⟨1456033689775872,[0, 7, 1, 4, 6]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,9432317002704587),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR08RRL : Box := [(0,9432317002704587),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR08RRL : native3View.lookup (638,2071,4,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2071,4,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(0,9432317002704587),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (638,2071,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR09L : Box := [(0,9432317002704587),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR09LL : Box := [(0,9432317002704587),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨11097775839513600,[0, 7, 8, 1, 4]⟩,.terminal⟩,⟨⟨42991239123058432,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16512545385580032,[0, 7, 1, 4]⟩,.terminal⟩,⟨⟨1456033689775872,[0, 7, 1, 4, 6]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,9432317002704587),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR09LRL : Box := [(0,9432317002704587),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR09LRL : native3View.lookup (638,2071,5,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2071,5,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,9432317002704587),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,9432317002704587),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (638,2071,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR10L : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR10LL : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨11097775839513600,[0, 7, 8, 1, 4]⟩,.terminal⟩,⟨⟨42991239123058432,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16512545385580032,[0, 7, 1, 4]⟩,.terminal⟩,⟨⟨1456033689775872,[0, 7, 1, 4, 6]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR10LRL : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR10LRL : native3View.lookup (638,2071,6,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2071,6,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR10RL : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨11097775839513600,[0, 7, 8, 1, 4]⟩,.terminal⟩,⟨⟨42991239123058432,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16512545385580032,[0, 7, 1, 4]⟩,.terminal⟩,⟨⟨1456033689775872,[0, 7, 1, 4, 6]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR10RRL : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 8 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (638,2071,6,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR11L : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR11LL : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨11097775839513600,[0, 7, 8, 1, 4]⟩,.terminal⟩,⟨⟨42991239123058432,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16512545385580032,[0, 7, 1, 4]⟩,.terminal⟩,⟨⟨1456033689775872,[0, 7, 1, 4, 6]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR11LRL : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR11LRL : native3View.lookup (638,2071,7,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2071,7,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (2,3) .done .done) .done))

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR11RL : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨11097775839513600,[0, 7, 8, 1, 4]⟩,.terminal⟩,⟨⟨42991239123058432,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16512545385580032,[0, 7, 1, 4]⟩,.terminal⟩,⟨⟨1456033689775872,[0, 7, 1, 4, 6]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR11RRL : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,0) .done .done) .done)

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 11, 5, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (638,2071,7,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,18864634005409174),(258209677949038070,259978237387045180),(0,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR12L : Box := [(9432317002704587,18864634005409174),(258209677949038070,259978237387045180),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨29739563314144000,[0, 7, 1, 4, 6]⟩,.terminal⟩,⟨⟨31816702583307008,[0, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨10501328140476928,[0, 7, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(9432317002704587,18864634005409174),(258209677949038070,259978237387045180),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR12RL : Box := [(9432317002704587,18864634005409174),(258209677949038070,259978237387045180),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR12RLL : Box := [(9432317002704587,14148475504056880),(258209677949038070,259978237387045180),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 4]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) (.branch (1,1) .done .done) .done)))

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(14148475504056880,18864634005409174),(258209677949038070,259978237387045180),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR12RLR : native3View.lookup (638,2078,2,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2078,2,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 0 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(9432317002704587,18864634005409174),(258209677949038070,259978237387045180),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (638,2078,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,18864634005409174),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR13L : Box := [(9432317002704587,18864634005409174),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨29739563314144000,[0, 7, 1, 4, 6]⟩,.terminal⟩,⟨⟨31816702583307008,[0, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨10501328140476928,[0, 7, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(9432317002704587,18864634005409174),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR13RL : Box := [(9432317002704587,18864634005409174),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR13RLL : Box := [(9432317002704587,14148475504056880),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done (.branch (2,3) .done .done))) .done))

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(14148475504056880,18864634005409174),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR13RLR : native3View.lookup (638,2078,3,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2078,3,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 0 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(9432317002704587,18864634005409174),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (638,2078,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,18864634005409174),(258209677949038070,259978237387045180),(0,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR14L : Box := [(9432317002704587,18864634005409174),(258209677949038070,259978237387045180),(0,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR14LL : Box := [(9432317002704587,18864634005409174),(258209677949038070,259978237387045180),(0,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR14LLL : Box := [(9432317002704587,14148475504056880),(258209677949038070,259978237387045180),(0,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR14LLL : native3View.lookup (638,2080,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2080,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(14148475504056880,18864634005409174),(258209677949038070,259978237387045180),(0,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨33859861624585472,[0, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨38197732413342464,[0, 7, 1, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 0 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(9432317002704587,18864634005409174),(258209677949038070,259978237387045180),(0,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,18864634005409174),(258209677949038070,259978237387045180),(0,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR14RL : Box := [(9432317002704587,18864634005409174),(258209677949038070,259978237387045180),(0,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR14RLL : Box := [(9432317002704587,14148475504056880),(258209677949038070,259978237387045180),(0,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR14RLL : native3View.lookup (638,2080,1,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2080,1,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(14148475504056880,18864634005409174),(258209677949038070,259978237387045180),(0,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨33859861624585472,[0, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨38197732413342464,[0, 7, 1, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 0 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(9432317002704587,18864634005409174),(258209677949038070,259978237387045180),(0,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (638,2080,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,18864634005409174),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR15L : Box := [(9432317002704587,18864634005409174),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR15LL : Box := [(9432317002704587,18864634005409174),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR15LLL : Box := [(9432317002704587,14148475504056880),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done (.branch (2,3) .done .done))) .done))

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(14148475504056880,18864634005409174),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨33859861624585472,[0, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨38197732413342464,[0, 7, 1, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 0 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(9432317002704587,18864634005409174),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(9432317002704587,18864634005409174),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR15RL : Box := [(9432317002704587,18864634005409174),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR15RLL : Box := [(9432317002704587,14148475504056880),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR15RLL : native3View.lookup (638,2080,2,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2080,2,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(14148475504056880,18864634005409174),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨33859861624585472,[0, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨38197732413342464,[0, 7, 1, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 0 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(9432317002704587,18864634005409174),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 3, 11, 5, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,0) (.branch (0,3) .done .done) .done) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (638,2080,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0638B008
